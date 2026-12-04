############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for lemmas over odd powers of degree five and more, (* x x x x x),
# in the Lean reconstruction through the sat.smt clause log. Round 15
# certified cubes: a bound on x bounds x^3 through a fact times a shifted
# square, 1 - x^3 = (1 - x) ((x + 1/2)^2 + 3/4). A fifth, seventh, or ninth
# power is bounded the same way only by a polynomial of higher degree,
# 1 - x^n = (1 - x) (1 + x + ... + x^(n-1)), whose second factor the search
# (products of two facts per round, squares of atoms and of an atom plus a
# constant) does not reach. Z3 refutes (= (* x x x x x) 2) at once, the
# exporter accepts it, and Lean rejects the certificate: the cnf lemma
# (x^5 = 2, x <= 1 -> False) is left to grind, which fails. Even powers and
# the roots of exact powers verify today. Validation without Lean, and
# end-to-end checks that need the z3 executable and the pinned Lean
# toolchain.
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

_X = "(declare-const x Int)\n"


def _numeral(value):
    return "(- %d)" % -value if value < 0 else "%d" % value


def _power(degree):
    return "(* %s)" % " ".join(["x"] * degree)


def _power_is(degree, value):
    return _X + "(assert (= %s %s))\n(check-sat)\n" % (_power(degree), _numeral(value))


# Documented inputs, all unsat (z3 answers at once); each exports and, on
# the build of 2026-12-04 (580d3f02a), fails in Lean.
POWER_INPUTS = {
    "fifth_power_is_two": _power_is(5, 2),
    "fifth_power_is_three": _power_is(5, 3),
    "fifth_power_is_minus_two": _power_is(5, -2),
    "seventh_power_is_two": _power_is(7, 2),
    "seventh_power_is_minus_three": _power_is(7, -3),
    "ninth_power_is_two": _power_is(9, 2),
}

# Inputs over higher powers that verify today, kept as regressions.
POWER_REGRESSIONS = {
    "fourth_power_is_two": _power_is(4, 2),
    "sixth_power_is_three": _power_is(6, 3),
    "fifth_power_root": _X + "(assert (= %s 32))\n(assert (> x 0))\n(assert (not (= x 2)))\n(check-sat)\n"
                        % _power(5),
    "fifth_power_between": _X + "(assert (> %s 1))\n(assert (< %s 32))\n(check-sat)\n" % (_power(5), _power(5)),
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestPowerRefutations(unittest.TestCase):
    """The polynomial search over odd powers, without z3's executable or Lean."""

    x = 0
    one = Fraction(1)

    def facts(self, degree, upper=None, lower=None, power_equals=None, power_at_least=None, power_at_most=None):
        x, one, power = self.x, self.one, (self.x,) * degree
        facts = []
        if upper is not None:
            facts.append((False, {(x,): -one, (): upper * one}))  # 0 <= upper - x
        if lower is not None:
            facts.append((False, {(x,): one, (): -lower * one}))  # 0 <= x - lower
        if power_equals is not None:
            facts.append((True, {power: one, (): -power_equals * one}))
        if power_at_least is not None:
            facts.append((False, {power: one, (): -power_at_least * one}))
        if power_at_most is not None:
            facts.append((False, {power: -one, (): power_at_most * one}))
        return facts

    def test_a_bound_bounds_an_odd_power(self):
        # x <= 1 gives x^n <= 1 for odd n (over the reals too); x >= -1
        # gives x^n >= -1.
        for name, facts in [
                ("x <= 1, x^5 = 2", self.facts(5, upper=1, power_equals=2)),
                ("x <= 1, x^5 >= 2", self.facts(5, upper=1, power_at_least=2)),
                ("x >= -1, x^5 <= -2", self.facts(5, lower=-1, power_at_most=-2)),
                ("x <= 1, x^7 = 2", self.facts(7, upper=1, power_equals=2))]:
            with self.subTest(name=name):
                self.assertIsNotNone(proof_certificate.polynomial_refutation(facts))

    def test_satisfiable_power_facts_have_no_refutation(self):
        for name, facts in [
                ("x >= 1, x^5 <= 1 (x = 1)", self.facts(5, lower=1, power_at_most=1)),
                ("x <= 2, x^5 = 32 (x = 2)", self.facts(5, upper=2, power_equals=32)),
                ("x <= 1, x^5 >= 1 (x = 1)", self.facts(5, upper=1, power_at_least=1)),
                ("x >= -1, x^7 <= -1 (x = -1)", self.facts(7, lower=-1, power_at_most=-1))]:
            with self.subTest(name=name):
                self.assertIsNone(proof_certificate.polynomial_refutation(facts))


class TestPowerLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def _verify_all(self, inputs):
        certificates = {}
        for name, source in inputs.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = _export(source)
                self.assertFalse(_hints(certificates[name]) & {"nla-unsupported", "nlsat-assumed", "unsupported"})
        lean_test_support.prefetch((inputs[name], certificate) for name, certificate in certificates.items())
        for name, certificate in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, inputs[name], certificate=certificate)
        self.assertEqual(set(certificates), set(inputs))

    def test_odd_power_inputs_verify(self):
        self._verify_all(POWER_INPUTS)

    def test_power_regressions_verify(self):
        self._verify_all(POWER_REGRESSIONS)


if __name__ == "__main__":
    unittest.main()
