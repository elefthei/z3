############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for products of record fields: rational arithmetic as SBV (the
# Haskell SMT library) writes it, a record of a numerator and a
# denominator compared by cross multiplication, in the Lean reconstruction
# through the sat.smt clause log. z3test's regressions/smt2/10220.smt2 is
# such an input. Z3 refutes them at once with a lemma of its nonlinear
# solver (hint nla-unsupported) whose logged clause is empty: every literal
# is false at the base level, so the replay takes the complements of the
# hint's literals as the lemma (_Replay._nonlinear_lemma), finds their
# polynomial refutation, and derives the empty clause from the lemma by unit
# propagation. The hint writes some equalities between a field read through
# the datatype's constructor and a product the other way around from the
# units the log derived (it has (= (* -1 d1) (numerator (mk n1 d1))) where
# the unit is (= (numerator (mk n1 d1)) (* -1 d1))), the replay's keys tell
# the two apart, the unit propagation fails, and the refutation is rejected:
# "the refutation uses a lemma of the nonlinear solver, which is not
# certified: nla-unsupported". The same arithmetic over Int constants, or
# with the empty clause's literals written as the units, is certified.
# Validation without Lean, and end-to-end checks that need the z3 executable
# and the pinned Lean toolchain.
############################################
from fractions import Fraction
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_datatype import _check_in_lean
from test_proof_to_lean_lia import _hints, _z3_available

# z3test regressions/smt2/10220.smt2, verbatim but for a final newline (MIT license, Copyright (c)
# Microsoft Corporation): s0 = -1/5, s1 = -1/1, and s0 - s1 is not 4/5.
Z3TEST_10220 = """(declare-datatype SBVRational ((SBV.Rational (sbv.rat.numerator Int) (sbv.rat.denominator Int))))
(define-fun sbv.rat.eq ((x SBVRational) (y SBVRational)) Bool
   (= (* (sbv.rat.numerator   x) (sbv.rat.denominator y))
      (* (sbv.rat.denominator x) (sbv.rat.numerator   y)))
)
(define-fun sbv.rat.notEq ((x SBVRational) (y SBVRational)) Bool
   (not (sbv.rat.eq x y))
)
(define-fun s2 () SBVRational (SBV.Rational (- 1) 5))
(define-fun s4 () SBVRational (SBV.Rational (- 1) 1))
(define-fun s6 () SBVRational (SBV.Rational 4 5))
(declare-fun s0 () SBVRational)
(assert (< 0 (sbv.rat.denominator s0)))
(declare-fun s1 () SBVRational)
(assert (< 0 (sbv.rat.denominator s1)))
(define-fun s3 () Bool (sbv.rat.eq s0 s2))
(define-fun s5 () Bool (sbv.rat.eq s1 s4))
(define-fun s7 () Int (sbv.rat.numerator s0))
(define-fun s8 () Int (sbv.rat.denominator s1))
(define-fun s9 () Int (* s7 s8))
(define-fun s10 () Int (sbv.rat.numerator s1))
(define-fun s11 () Int (sbv.rat.denominator s0))
(define-fun s12 () Int (* s10 s11))
(define-fun s13 () Int (- s9 s12))
(define-fun s14 () Int (* s8 s11))
(define-fun s15 () SBVRational (SBV.Rational s13 s14))
(define-fun s16 () Bool (sbv.rat.eq s6 s15))
(assert s3)
(assert s5)
(assert (not s16))
(check-sat)
"""

_HEAD = """(declare-datatype SBVRational ((SBV.Rational (sbv.rat.numerator Int) (sbv.rat.denominator Int))))
(define-fun sbv.rat.eq ((x SBVRational) (y SBVRational)) Bool
   (= (* (sbv.rat.numerator x) (sbv.rat.denominator y))
      (* (sbv.rat.denominator x) (sbv.rat.numerator y))))
"""


def _rational(name, value):
    numerator = "(- %d)" % -value.numerator if value.numerator < 0 else "%d" % value.numerator
    return "(define-fun %s () SBVRational (SBV.Rational %s %d))\n" % (name, numerator, value.denominator)


def sbv_instance(first, second, operator):
    """s0 = first and s1 = second as SBV rationals with positive denominators, and s0 op s1 (op + or -),
    computed by cross multiplication, is not the rational it is: unsat."""
    result = first - second if operator == "-" else first + second
    return (_HEAD + _rational("ka", first) + _rational("kb", second) + _rational("kr", result) + """(declare-fun s0 () SBVRational)
(assert (< 0 (sbv.rat.denominator s0)))
(declare-fun s1 () SBVRational)
(assert (< 0 (sbv.rat.denominator s1)))
(assert (sbv.rat.eq s0 ka))
(assert (sbv.rat.eq s1 kb))
(assert (not (sbv.rat.eq kr (SBV.Rational (%s (* (sbv.rat.numerator s0) (sbv.rat.denominator s1))
  (* (sbv.rat.numerator s1) (sbv.rat.denominator s0))) (* (sbv.rat.denominator s0) (sbv.rat.denominator s1))))))
(check-sat)
""" % operator)


# Pinned instances on which the build of 2026-12-03 (f74e8a255) rejects the
# refutation for the empty nla-unsupported clause, and two that it certifies
# (its lemma's logged clause is not empty), kept as regressions.
SBV_INPUTS = {
    "z3test_10220": Z3TEST_10220,
    "difference_of_negatives": sbv_instance(Fraction(-1, 5), Fraction(-1, 1), "-"),
    "sum_of_halves_and_thirds": sbv_instance(Fraction(1, 2), Fraction(1, 3), "+"),
    "difference_of_thirds_and_sixths": sbv_instance(Fraction(2, 3), Fraction(1, 6), "-"),
    "difference_of_one_and_a_half": sbv_instance(Fraction(1, 1), Fraction(1, 2), "-"),
    "sum_of_quarters": sbv_instance(Fraction(3, 4), Fraction(-1, 4), "+"),
    "sum_of_sevenths": sbv_instance(Fraction(-2, 7), Fraction(3, 7), "+"),
}

# The same arithmetic as 10220 over Int constants (no record): already
# certified, the control that the gap is in reading the hint, not in the
# polynomial search or in Lean.
FLAT_10220 = """(set-logic QF_NIA)
(declare-const n0 Int)
(declare-const d0 Int)
(declare-const n1 Int)
(declare-const d1 Int)
(assert (< 0 d0))
(assert (< 0 d1))
(assert (= (* n0 5) (* (- 1) d0)))
(assert (= n1 (* (- 1) d1)))
(assert (not (= (* 4 (* d0 d1)) (- (* 5 (* n0 d1)) (* 5 (* n1 d0))))))
(check-sat)
"""


def _export(source):
    # Z3's trimmer gives up on some of these logs ("the empty clause is a
    # theory axiom whose premises are unknown") and the exporter replays the
    # untrimmed log, with a warning.
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestRecordProductExport(unittest.TestCase):
    """The clause-log certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_the_flat_control_is_certified_by_an_nla_lemma(self):
        self.assertIn("nla", _hints(_export(FLAT_10220)))

    def test_lemmas_with_an_empty_logged_clause_are_certified(self):
        for name, source in SBV_INPUTS.items():
            with self.subTest(name=name):
                certificate = _export(source)
                hints = _hints(certificate)
                # The nonlinear solver's lemma is proved by a polynomial
                # refutation (an nla th-lemma), never left uncertified.
                self.assertIn("nla", hints)
                self.assertNotIn("nla-unsupported", hints)


class TestRecordProductLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_sbv_rationals_verify(self):
        certificates = {}
        for name, source in SBV_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = _export(source)
        lean_test_support.prefetch((SBV_INPUTS[name], certificate) for name, certificate in certificates.items())
        for name, certificate in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, SBV_INPUTS[name], certificate=certificate)
        self.assertEqual(set(certificates), set(SBV_INPUTS))

    def test_the_flat_control_verifies(self):
        _check_in_lean(self, FLAT_10220, certificate=_export(FLAT_10220))


if __name__ == "__main__":
    unittest.main()
