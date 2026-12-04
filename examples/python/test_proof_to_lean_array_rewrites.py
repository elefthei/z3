############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for rewrites and lemmas that relate two array-term DAGs equal
# modulo Z3's rewriter, in the Lean reconstruction through the sat.smt
# clause log. A chain of stores and array ites, let-shared level by level,
# is compared with the chain Z3's rewriter makes of it: (ite c m m) is m,
# (store (store m i v) i w) is (store m i w), (ite (not c) x y) is
# (ite c y x). The certificate ties the input to the rewritten clauses by
# one rewrite or cnf lemma whose literals read the two chains at an index;
# its Lean proof states each store and ite node as a fact and calls omega or
# grind on the whole, which case-splits on every ite condition and every
# index equality, 2^n cases, and exhausts its heartbeats ("(deterministic)
# timeout at `isDefEq`" or "`whnf`"). This is backlog item 21, the cnf
# lemma of SMT-LIB QF_AUFLIA cvc/dlx-regfile (a 570-gate processor-state
# array DAG), in small. The equality of the two chains holds node by node
# (ite_self, the store-over-store rule, ite of a negation, congruence),
# which a proof can state and chain without any case split. Validation
# without Lean, and end-to-end checks that need the z3 executable and the
# pinned Lean toolchain.
############################################
from pathlib import Path
import sys
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_datatype import _check_in_lean
from test_proof_to_lean_lia import _z3_available

# Level k of each chain over the level below it (?m on the input's side,
# ?n on the rewritten side): the input's form and the form Z3's rewriter
# gives it.
_LEVELS = {
    "ite_of_equal_branches": ("(store (ite c{k} ?m{k} ?m{k}) i{k} w{k})", "(store ?n{k} i{k} w{k})"),
    "store_over_store": ("(ite c{k} (store (store ?m{k} i{k} v{k}) i{k} w{k}) ?m{k})",
                         "(ite c{k} (store ?n{k} i{k} w{k}) ?n{k})"),
    "negated_condition": ("(ite (not c{k}) ?m{k} (store ?m{k} i{k} w{k}))", "(ite c{k} (store ?n{k} i{k} w{k}) ?n{k})"),
}


def array_rewrite_instance(kind, depth):
    """(not (= (select M j) (select N j))) for the chains M and N of depth levels of kind: unsat."""
    lines = ["(declare-fun a () (Array Int Int))"]
    for name in ("i", "v", "w"):
        lines += ["(declare-fun %s%d () Int)" % (name, k) for k in range(depth)]
    lines += ["(declare-fun c%d () Bool)" % k for k in range(depth)]
    lines += ["(declare-fun j () Int)"]
    left, right = _LEVELS[kind]
    opening, closing = "(let ((?m0 a) (?n0 a)) ", ")"
    for k in range(depth):
        opening += "(let ((?m%d %s) (?n%d %s)) " % (k + 1, left.format(k=k), k + 1, right.format(k=k))
        closing += ")"
    lines.append("(assert %s(not (= (select ?m%d j) (select ?n%d j)))%s)" % (opening, depth, depth, closing))
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


# Unsat inputs that fail in Lean today, out of heartbeats after two to four
# minutes each on the loop machine. (negated_condition at depth 10 fails
# the same way, after another four minutes; it is left out to bound the
# time this test takes until the fix.)
REWRITE_INPUTS = {
    "store_over_store_64": array_rewrite_instance("store_over_store", 64),
    "ite_of_equal_branches_16": array_rewrite_instance("ite_of_equal_branches", 16),
}
# Shallower chains that verify today (in 3.6 s, 6.8 s, 1.3 s), kept as
# regressions.
REWRITE_REGRESSIONS = {
    "store_over_store_16": array_rewrite_instance("store_over_store", 16),
    "ite_of_equal_branches_10": array_rewrite_instance("ite_of_equal_branches", 10),
    "negated_condition_4": array_rewrite_instance("negated_condition", 4),
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestArrayRewriteCertificates(unittest.TestCase):
    """The certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_the_inputs_export(self):
        # The premise: every input is unsat and exports through the clause
        # log; what fails is Lean.
        for name, source in dict(REWRITE_INPUTS, **REWRITE_REGRESSIONS).items():
            with self.subTest(name=name):
                certificate = _export(source)
                self.assertEqual(certificate["result"], "unsat")


class TestArrayRewriteLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_rewritten_array_chains_verify(self):
        # One Lean run each: a batch that fails is checked again one by one.
        for name, source in REWRITE_INPUTS.items():
            with self.subTest(name=name):
                _check_in_lean(self, source, certificate=_export(source))

    def test_short_rewritten_array_chains_verify(self):
        certificates = {name: _export(source) for name, source in REWRITE_REGRESSIONS.items()}
        lean_test_support.prefetch((REWRITE_REGRESSIONS[name], certificate)
                                   for name, certificate in certificates.items())
        for name, certificate in certificates.items():
            with self.subTest(name=name):
                _check_in_lean(self, REWRITE_REGRESSIONS[name], certificate=certificate)


if __name__ == "__main__":
    unittest.main()
