############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for clauses Z3 assumes on its nonlinear solver's word (nlsat), in
# the Lean reconstruction through the sat.smt clause log. Such a clause is
# logged as an assumption with an nlsat-assumed hint that lists the facts it
# rests on, and the logged clause loses the literals false at the base
# level, just as a lemma of the nonlinear solver does (round 4):
#   (define-const $62 Proof (nlsat-assumed 1 $8 1 $25))   ; (= (* x x) 4), (<= x (- 1))
#   ; assumed $62
#   (assume $61)                                          ; (<= x (- 2))
# The replay ties an assumed clause to the assertions (a cnf lemma) unless
# the clause alone has a polynomial refutation; it does not read the hint.
# (<= x (- 2)) alone follows from the assertions only through congruence
# and the square together, which the cnf lemma's tactics do not find, and
# Lean rejects the certificate. With the hint's facts the lemma
# (or (not (= (* x x) 4)) (not (<= x (- 1))) (<= x (- 2))) is polynomial
# (x pinned to -1 has square 1), an nla th-lemma, and the logged clause
# follows by unit propagation. z3test's regressions/smt2/nl37.smt2 has two
# such queries. Validation without Lean, and end-to-end checks that need
# the z3 executable and the pinned Lean toolchain.
############################################
import re
from pathlib import Path
import sys
import tempfile
import unittest
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
import lean_test_support
import proof_to_lean
from test_proof_to_lean_datatype import _check_in_lean
from test_proof_to_lean_lia import _hints, _z3_available

# z3test regressions/smt2/nl37.smt2, verbatim (MIT license, Copyright (c)
# Microsoft Corporation). Queries 2 and 5 are (= (* x x) 2) over Int.
Z3TEST_NL37 = """
; Copyright (c) 2015 Microsoft Corporation
(set-option :pp.decimal true)
(declare-const x Int)
(declare-const y Int)
(push)
(assert
  (and
   (= (* x y) 0)
   (not (= x 0))
   (not (= y 0))))
(check-sat)
(pop)
(check-sat)
(assert (= (* x x) 2))
(check-sat)

(reset)

(declare-const x Real)
(declare-const y Real)
(assert
  (and
   (= (* x y) 0.0)
   (not (= x 0.0))
   (not (= y 0.0))))
(check-sat)

(reset)
(set-logic QF_NIA)
(set-option :auto-config true)
(set-option :produce-models true)
(declare-const x Int)
(declare-const y Int)
(assert
  (and
   (= (* x y) 0)
   (not (= x 0))
   (not (= y 0))))
(check-sat)

(reset)

(set-logic QF_NIA)
(set-option :auto-config true)
(set-option :produce-models true)
(declare-const x Int)
(assert (= (* x x) 2))
(check-sat)

(reset)

(set-logic QF_NRA)
(set-option :auto-config true)
(set-option :produce-models true)
(declare-const x Real)
(assert (= (* x x) 2.0))
(assert (< x 0.0))
(check-sat)
(get-model)
"""

_DECLARATIONS = "(declare-const x Int)\n(declare-const y Int)\n(declare-fun f (Int) Int)\n"

# Documented inputs, all unsat: (source, query). Each refutation uses a
# clause nlsat assumed that lost its hint's literals.
ASSUMED_INPUTS = {
    "z3test_nl37_q2": (Z3TEST_NL37, 2),
    "z3test_nl37_q5": (Z3TEST_NL37, 5),
    # A square selects one of two branches of a function.
    "square_four_through_a_function": (_DECLARATIONS + "(assert (= (* x x) 4))\n(assert (= (f x) 1))\n"
                                       "(assert (= (f 2) 0))\n(assert (= (f (- 2)) 0))\n(check-sat)\n", None),
    "square_nine_through_a_function": (_DECLARATIONS + "(assert (= (* x x) 9))\n(assert (= (f x) 1))\n"
                                       "(assert (= (f 3) 0))\n(assert (= (f (- 3)) 0))\n(check-sat)\n", None),
    "square_four_selects_a_branch": (_DECLARATIONS + "(assert (= (* x x) 4))\n(assert (> (f x) 0))\n"
                                     "(assert (<= (f 2) 0))\n(assert (<= (f (- 2)) 0))\n(check-sat)\n", None),
    # A product of two terms equal to one.
    "product_one_selects_a_branch": (_DECLARATIONS + "(assert (= (* x y) 1))\n(assert (> (f x) 0))\n"
                                     "(assert (<= (f 1) 0))\n(assert (<= (f (- 1)) 0))\n(check-sat)\n", None),
}

# (define-const $h Proof (nlsat-assumed 1 $a 1 $b)) ; assumed $h, then a
# unit (assume $c): a clause that lost both of its hint's facts.
_UNIT_ASSUMED = re.compile(r"\(define-const (\$\d+) Proof \(nlsat-assumed 1 (\$\d+) 1 (\$\d+)\)\)\n"
                           r"; assumed \1\n\(assume \$\d+\)")


def _export(source, query=None):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source, query=query)


class TestNlsatAssumedValidation(unittest.TestCase):
    """The clause logs and the certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def _log(self, name):
        source, query = ASSUMED_INPUTS[name]
        commands, _, _ = proof_certificate.query_snapshot(source, query)
        return source, query, proof_clause_log.run_clause_log(proof_certificate.default_z3_executable(), commands)

    def test_the_inputs_assume_clauses_that_lost_their_hint(self):
        # The premise of this file: each log has an nlsat-assumed unit whose
        # hint lists two facts the unit no longer mentions.
        for name in ASSUMED_INPUTS:
            with self.subTest(name=name):
                _, _, log = self._log(name)
                self.assertIn("nlsat-assumed", log)
        for name in ("z3test_nl37_q2", "square_four_through_a_function"):
            with self.subTest(name=name):
                _, _, log = self._log(name)
                self.assertRegex(log, _UNIT_ASSUMED)

    def test_assumed_clauses_with_their_hint_are_nla_lemmas(self):
        # With the hint's facts the assumed clause is a polynomial lemma (an
        # nla th-lemma); the certificate holds no hint nothing certifies.
        for name, (source, query) in ASSUMED_INPUTS.items():
            with self.subTest(name=name):
                certificate = _export(source, query)
                hints = _hints(certificate)
                self.assertIn("nla", hints)
                self.assertFalse(hints & {"nlsat-assumed", "nla-unsupported", "unsupported"}, hints)
                text = proof_to_lean.reconstruct(source, certificate)
                self.assertNotIn("sorry", text)
        # nl37's square has no other source of a cnf lemma: its assumed
        # clauses are lemmas over the square alone, not bridges to the
        # assertion (today the unit (<= x (- 2)) is a cnf lemma Lean rejects).
        for name in ("z3test_nl37_q2", "z3test_nl37_q5"):
            source, query = ASSUMED_INPUTS[name]
            with self.subTest(name=name, check="no cnf bridge"):
                self.assertNotIn("cnf", _hints(_export(source, query)))

    def test_a_hint_without_the_facts_the_clause_needs_certifies_nothing(self):
        # The same log with the hint's second fact replaced by its first:
        # (= (* x x) 4) alone does not give (<= x (- 2)) (x = 2). The replay
        # must not make an nla lemma of it; whatever it exports, Lean must
        # not accept a lemma that the hint does not support.
        source, query, log = self._log("square_four_through_a_function")
        match = _UNIT_ASSUMED.search(log)
        self.assertIsNotNone(match, log)
        hint, first, second = match.group(1), match.group(2), match.group(3)
        tampered = log.replace("(define-const %s Proof (nlsat-assumed 1 %s 1 %s))" % (hint, first, second),
                               "(define-const %s Proof (nlsat-assumed 1 %s 1 %s))" % (hint, first, first))
        self.assertNotEqual(tampered, log)
        context = z3.Context()
        assertions, fragment = proof_certificate.parse_assertions(source, context, integer=True, query=query)
        try:
            certificate = proof_clause_log.build_certificate(source, fragment, assertions, tampered, context)
        except proof_certificate.ProofExportError:
            return
        try:
            text = proof_to_lean.reconstruct(source, certificate)
        except proof_to_lean.ReconstructionError:
            return
        # The input is unsat, so a certificate may still verify, but only by
        # tying the clause to the assertions, not by a lemma from the hint:
        # no nla lemma concludes (<= x (- 2)) from (= (* x x) 4) alone.
        graph = proof_to_lean._validate_graph(source, certificate)
        for node in range(len(graph.nodes)):
            if graph.kind(node) == z3.Z3_OP_PR_TH_LEMMA and graph.decl(node).parameters[:1] == ("nla",):
                self.assertIsNotNone(proof_to_lean._polynomial_certificate(graph, node))
        self.assertNotIn("sorry", text)


class TestNlsatAssumedLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_assumed_clauses_verify(self):
        certificates = {name: (source, _export(source, query)) for name, (source, query) in ASSUMED_INPUTS.items()}
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name):
                _check_in_lean(self, source, certificate=certificate)


if __name__ == "__main__":
    unittest.main()
