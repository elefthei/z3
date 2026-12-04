############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for cnf lemmas over assertions whose Boolean ite structure is a
# shared DAG (let-bound subformulas used twice per level), in the Lean
# reconstruction through the sat.smt clause log. Z3's rewriter turns such
# an assertion into the clauses it assumes, and the replay ties them to the
# assertion by one cnf lemma. Its Lean proof states the term-level ite
# gates as facts, unfolds the formulas, and calls omega or grind; on a DAG
# of depth n the unfolded formula has 2^n leaves, and grind exhausts its
# heartbeats ("(deterministic) timeout at `isDefEq`") from depth 8 on (a 1.7
# KB input), so Lean rejects a certificate of an input Z3 refutes at once.
# SMT-LIB's QF_AUFLIA cvc/dlx-regfile (z3test regressions/smtlib-sample,
# processor verification: one 10 KB assertion of nested lets over arrays
# and uninterpreted functions) fails the same way, on its one cnf lemma
# ("timeout at `whnf`"). Validation without Lean, and end-to-end checks
# that need the z3 executable and the pinned Lean toolchain.
############################################
from pathlib import Path
import random
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_datatype import _check_in_lean
from test_proof_to_lean_lia import _z3_available


def shared_ite_instance(depth, seed):
    """The negation of a valid formula: a chain of depth levels, each (ite c_k L (ite d_k L T_k)) over the
    let-bound level L below it, whose leaves T are valid facts over array reads through ites, an
    uninterpreted function over an ite, and a store read at another index."""
    rng = random.Random(seed)
    lines = ["(declare-fun a%d () (Array Int Int))" % k for k in range(3)]
    lines += ["(declare-fun i%d () Int)" % k for k in range(4)]
    lines += ["(declare-fun v%d () Int)" % k for k in range(3)]
    lines += ["(declare-fun c%d () Bool)" % k for k in range(depth)]
    lines += ["(declare-fun d%d () Bool)" % k for k in range(depth)]
    lines += ["(declare-fun F (Int) Int)"]

    def valid():
        a, i, j = "a%d" % rng.randrange(3), "i%d" % rng.randrange(4), "i%d" % rng.randrange(4)
        v, c = "v%d" % rng.randrange(3), "c%d" % rng.randrange(depth)
        kind = rng.randrange(3)
        if kind == 0:
            return ("(= (select (ite %s (store %s %s %s) %s) %s) (ite (and %s (= %s %s)) %s (select %s %s)))"
                    % (c, a, i, v, a, j, c, i, j, v, a, j))
        if kind == 1:
            return "(= (F (ite %s %s %s)) (ite (ite %s false true) (F %s) (F %s)))" % (c, i, j, c, j, i)
        return "(or (= %s %s) (= (select (store %s %s %s) %s) (select %s %s)))" % (i, j, a, i, v, j, a, j)

    body = valid()
    for level in range(depth):
        body = "(let ((?l%d %s)) (ite c%d ?l%d (ite d%d ?l%d %s)))" % (level, body, level, level, level, level,
                                                                    valid())
    lines += ["(assert (not %s))" % body, "(check-sat)"]
    return "\n".join(lines) + "\n"


# Unsat inputs that fail in Lean today (each after about two minutes, out
# of heartbeats), and depths that verify today (depth 7 in 35 s, depth 6 in
# 9 s), kept as regressions.
SHARED_INPUTS = {"depth_%d_seed_%d" % (depth, seed): shared_ite_instance(depth, seed)
                 for depth, seed in ((8, 1), (12, 1))}
SHARED_REGRESSIONS = {"depth_%d_seed_%d" % (depth, seed): shared_ite_instance(depth, seed)
                      for depth, seed in ((4, 1), (6, 1))}

# SMT-LIB QF_AUFLIA cvc/dlx-regfile.smt2 (z3test regressions/smtlib-sample;
# SMT-LIB release 2025, CC BY 4.0; source header kept in the file).
DLX_REGFILE = _EXAMPLES / "data" / "QF_AUFLIA_dlx-regfile.smt2"


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


def _hint_counts(certificate):
    counts = {}
    for declaration in certificate["declarations"]:
        if declaration["name"] == "th-lemma":
            counts[declaration["parameters"][0]] = counts.get(declaration["parameters"][0], 0) + 1
    return counts


class TestSharedIteCertificates(unittest.TestCase):
    """The certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_each_refutation_rests_on_one_cnf_lemma(self):
        # The premise: one cnf lemma ties Z3's simplified clauses to the
        # shared assertion; the rest are array and euf lemmas.
        for name, source in dict(SHARED_INPUTS, **SHARED_REGRESSIONS).items():
            with self.subTest(name=name):
                self.assertEqual(_hint_counts(_export(source)).get("cnf"), 1)


class TestSharedIteLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def _verify_all(self, inputs, batch=True):
        certificates = {name: _export(source) for name, source in inputs.items()}
        if batch:
            lean_test_support.prefetch((inputs[name], certificate) for name, certificate in certificates.items())
        for name, certificate in certificates.items():
            with self.subTest(name=name):
                _check_in_lean(self, inputs[name], certificate=certificate)

    def test_shared_ite_assertions_verify(self):
        # One Lean run each: a batch that fails is checked again one by one.
        self._verify_all(SHARED_INPUTS, batch=False)

    def test_shallow_shared_ite_assertions_verify(self):
        self._verify_all(SHARED_REGRESSIONS)

    @lean_test_support.slow("SMT-LIB dlx-regfile: 7.5 MB of Lean, over 3 minutes to fail today")
    def test_dlx_regfile_verifies(self):
        source = DLX_REGFILE.read_text()
        certificate = _export(source)
        self.assertEqual(_hint_counts(certificate).get("cnf"), 1)
        _check_in_lean(self, source, certificate=certificate)


if __name__ == "__main__":
    unittest.main()
