############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for lemmas over cubes, (* x x x), in the Lean reconstruction through
# the sat.smt clause log. The pipeline certifies a theory lemma over
# products when the facts its literals deny have a polynomial refutation
# (proof_certificate.polynomial_refutation): products of two facts, the
# square of every atom, an equality times an atom. Over a cube that is not
# enough: x <= 1 bounds x^3 by 1 only through 1 - x^3 = (1 - x) (x^2 + x + 1)
# and x^2 + x + 1 = (x + 1/2)^2 + 3/4 > 0, a fact times the square of an
# atom plus a constant (or, over Int, x (x + 1) >= 0). Z3 refutes
# (= (* x x x) 2) and (= (* x x x) 8) with x != 2 at once, the exporter
# accepts them, and Lean rejects the certificate: the cut or cnf lemma
# (x^3 = 2, x <= 1 -> False) is left to grind, which fails. Validation
# without Lean, and end-to-end checks that need the z3 executable and the
# pinned Lean toolchain.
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

_X = "(declare-const x Int)\n(declare-const y Int)\n"


def _numeral(value):
    return "(- %d)" % -value if value < 0 else "%d" % value


def _cube_is(value):
    return _X + "(assert (= (* x x x) %s))\n(check-sat)\n" % _numeral(value)


def _cube_root(value, root):
    return _X + "(assert (= (* x x x) %s))\n(assert (not (= x %s)))\n(check-sat)\n" % (_numeral(value),
                                                                                    _numeral(root))


# Documented inputs, all unsat (z3 answers at once); each exports and, on
# the build of 2026-12-04 (d427fda40), fails in Lean.
CUBE_INPUTS = {
    # No integer cube is 2, 3, 5, 26, -2: the cnf lemma tying the
    # nonlinear solver's split to the assertion is over the cube.
    "cube_is_two": _cube_is(2),
    "cube_is_three": _cube_is(3),
    "cube_is_five": _cube_is(5),
    "cube_is_twenty_six": _cube_is(26),
    "cube_is_minus_two": _cube_is(-2),
    # A cube's only integer root: the cut x <= 1 -> x^3 != 8.
    "cube_root_of_eight": _cube_root(8, 2),
    "cube_root_of_twenty_seven": _cube_root(27, 3),
    "cube_root_of_sixty_four": _cube_root(64, 4),
    # No integer between the cube roots of 1 and 8.
    "cube_between_one_and_eight": _X + "(assert (> (* x x x) 1))\n(assert (< (* x x x) 8))\n(check-sat)\n",
}

# Inputs over cubes that verify today, kept as regressions.
CUBE_REGRESSIONS = {
    "cube_root_of_one": _cube_root(1, 1),
    "cube_root_of_minus_eight": _cube_root(-8, -2),
    "cube_of_a_positive_is_positive": _X + "(assert (> x 0))\n(assert (< (* x x x) 0))\n(check-sat)\n",
    "cube_above_its_root": _X + "(assert (>= x 2))\n(assert (< (* x x x) 8))\n(check-sat)\n",
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestCubeRefutations(unittest.TestCase):
    """The polynomial search over cubes, without z3's executable or Lean."""

    x = 0
    one = Fraction(1)

    def facts(self, upper=None, lower=None, cube_equals=None, cube_at_least=None, cube_at_most=None):
        x, one = self.x, self.one
        facts = []
        if upper is not None:
            facts.append((False, {(x,): -one, (): upper * one}))  # 0 <= upper - x
        if lower is not None:
            facts.append((False, {(x,): one, (): -lower * one}))  # 0 <= x - lower
        if cube_equals is not None:
            facts.append((True, {(x, x, x): one, (): -cube_equals * one}))
        if cube_at_least is not None:
            facts.append((False, {(x, x, x): one, (): -cube_at_least * one}))
        if cube_at_most is not None:
            facts.append((False, {(x, x, x): -one, (): cube_at_most * one}))
        return facts

    def test_a_bound_bounds_the_cube(self):
        # x <= 1 gives x^3 <= 1 (by (1 - x) (x + 1/2)^2 and 1 - x, or over Int
        # (1 - x) x (x + 1)); likewise x >= -1 gives x^3 >= -1.
        for name, facts in [
                ("x <= 1, x^3 = 2", self.facts(upper=1, cube_equals=2)),
                ("x <= 1, x^3 = 8", self.facts(upper=1, cube_equals=8)),
                ("x <= 1, x^3 >= 2", self.facts(upper=1, cube_at_least=2)),
                ("x >= -1, x^3 <= -2", self.facts(lower=-1, cube_at_most=-2)),
                ("x <= 2, x^3 >= 9", self.facts(upper=2, cube_at_least=9))]:
            with self.subTest(name=name):
                self.assertIsNotNone(proof_certificate.polynomial_refutation(facts))

    def test_satisfiable_cube_facts_have_no_refutation(self):
        for name, facts in [
                ("x >= 1, x^3 <= 1 (x = 1)", self.facts(lower=1, cube_at_most=1)),
                ("x <= 2, x^3 = 8 (x = 2)", self.facts(upper=2, cube_equals=8)),
                ("x <= 1, x^3 >= 1 (x = 1)", self.facts(upper=1, cube_at_least=1)),
                ("x >= -2, x^3 <= -8 (x = -2)", self.facts(lower=-2, cube_at_most=-8))]:
            with self.subTest(name=name):
                self.assertIsNone(proof_certificate.polynomial_refutation(facts))


class TestCubeLeanIntegration(unittest.TestCase):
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

    def test_cube_inputs_verify(self):
        self._verify_all(CUBE_INPUTS)

    def test_cube_regressions_verify(self):
        self._verify_all(CUBE_REGRESSIONS)


if __name__ == "__main__":
    unittest.main()
