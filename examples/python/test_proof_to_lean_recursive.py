############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for recursive datatypes (lists, trees, mutually recursive
# datatypes) in the Lean reconstruction, certified through the sat.smt
# clause log. Non-recursive datatypes with fields are certified since
# 2026-12-03 (test_proof_to_lean_datatype.py); a recursive one is rejected
# by the frontend ("recursive datatypes are not supported"), although Z3
# refutes these inputs at once and its clause log justifies every step with
# the hints the pipeline already reads: datatype, euf, cc, farkas, rup. The
# new obligation is acyclicity: the datatype solver's occurs check logs a
# `datatype` lemma such as (or (not (= x (cons 1 y))) (not (= y (cons 2 x))))
# that no field of the current encoding implies (x = (cons 1 x) is unsat for
# a datatype, while the accessor of a value not built by its constructor may
# read anything, so (= x (tl x)) is satisfiable with x = nil). Validation
# without Lean, end-to-end checks that need the z3 executable and the pinned
# Lean toolchain, and hand-built certificates of satisfiable inputs that
# must never be published.
############################################
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_lia import _hints, _z3_available
from test_proof_to_lean_datatype import _check_in_lean, _declaration, _metadata, _node

# Z3 predeclares List, so the documented inputs name their lists otherwise.
_LIST = "(declare-datatypes ((IntList 0)) (((nil) (cons (hd Int) (tl IntList)))))\n"
_TREE = "(declare-datatypes ((Tree 0)) (((leaf (val Int)) (node (left Tree) (right Tree)))))\n"
_EVEN_ODD = ("(declare-datatypes ((Even 0) (Odd 0)) (((enil) (econs (ehd Int) (etl Odd))) "
             "((ocons (ohd Int) (otl Even)))))\n")

# Documented inputs, all unsat (z3 answers at once, with and without the
# exporter's preprocessing options).
RECURSIVE_INPUTS = {
    # Acyclicity: a list is never its own tail, directly or through a
    # cycle, at any depth.
    "occurs_check": _LIST + """(declare-const x IntList)
(assert (= x (cons 1 x)))
(check-sat)
""",
    "two_step_cycle": _LIST + """(declare-const x IntList)
(declare-const y IntList)
(assert (= x (cons 1 y)))
(assert (= y (cons 2 x)))
(check-sat)
""",
    "deep_occurs_check": _LIST + """(declare-const x IntList)
(declare-const a Int)
(assert (= x (cons a (cons 2 (cons 3 x)))))
(check-sat)
""",
    # Through an accessor: a cons is not its own tail.
    "tail_of_itself": _LIST + """(declare-const x IntList)
(assert ((_ is cons) x))
(assert (= (tl x) x))
(check-sat)
""",
    # A tree occurs in neither of its subtrees.
    "tree_occurs_in_a_subtree": _TREE + """(declare-const t Tree)
(declare-const u Tree)
(assert (= t (node u (node t u))))
(check-sat)
""",
    # A cycle through two mutually recursive datatypes.
    "mutual_cycle": _EVEN_ODD + """(declare-const e Even)
(declare-const o Odd)
(assert (= e (econs 1 o)))
(assert (= o (ocons 2 e)))
(check-sat)
""",
    # A cycle over lists of an uninterpreted sort (qf_uf).
    "lists_over_a_sort": """(declare-sort U 0)
(declare-datatypes ((UList 0)) (((unil) (ucons (uhd U) (utl UList)))))
(declare-const x UList)
(declare-const y UList)
(declare-const a U)
(declare-const b U)
(assert (= x (ucons a y)))
(assert (= y (ucons b x)))
(assert (not (= a b)))
(check-sat)
""",
    # What a recursive datatype shares with the others: distinct
    # constructors, injectivity (applied by Z3's rewriter before the
    # search), exhaustiveness, accessors reading back their arguments.
    "nil_is_not_cons": _LIST + """(declare-const x IntList)
(declare-const y IntList)
(declare-const a Int)
(assert (= x nil))
(assert (= x (cons a y)))
(check-sat)
""",
    "cons_is_injective": _LIST + """(declare-const x IntList)
(declare-const y IntList)
(declare-const a Int)
(declare-const b Int)
(assert (= (cons a x) (cons b y)))
(assert (or (not (= a b)) (not (= x y))))
(check-sat)
""",
    "every_list_is_nil_or_cons": _LIST + """(declare-const x IntList)
(assert (not ((_ is nil) x)))
(assert (not (= x (cons (hd x) (tl x)))))
(check-sat)
""",
    "second_element": _LIST + """(declare-const x IntList)
(declare-const a Int)
(assert (= x (cons 1 (cons a nil))))
(assert (> (hd (tl x)) a))
(check-sat)
""",
    # An uninterpreted length next to linear arithmetic.
    "length_function": _LIST + """(declare-fun len (IntList) Int)
(declare-const x IntList)
(assert (= (len nil) 0))
(assert (= (len (cons 1 nil)) (+ 1 (len nil))))
(assert (= x (cons 1 nil)))
(assert (not (= (len x) 1)))
(check-sat)
""",
}

# Moved here from the rejection lists of test_proof_to_lean_datatype.py
# (STILL_REJECTED) and test_proof_to_lean_enum.py
# (test_other_datatypes_are_rejected), where they pinned "recursive
# datatypes are not supported". All are unsat and must now verify.
FORMERLY_REJECTED = {
    "list_occurs_check": "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))\n(declare-const x L)\n"
                         "(assert (= x (cons 1 x)))\n(check-sat)\n",
    "mutual_tree_and_forest": "(declare-datatypes ((Tree 0) (Forest 0)) (((leaf) (node (kids Forest))) ((none) "
                              "(more (first Tree) (rest Forest)))))\n(declare-const t Tree)\n"
                              "(assert (= t (node (more t none))))\n(check-sat)\n",
    "list_nil_clash": "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))\n(declare-const x L)\n"
                      "(assert (not (= x nil)))\n(assert (= x nil))\n(check-sat)\n",
}

FRAGMENTS = {
    "occurs_check": "qf_uflia",
    "tree_occurs_in_a_subtree": "qf_uflia",
    "mutual_cycle": "qf_uflia",
    "lists_over_a_sort": "qf_uf",
    "length_function": "qf_uflia",
}

# Still outside the fragment, with the reason named.
STILL_REJECTED = {
    # Parametric datatypes moved to test_proof_to_lean_parametric.py's
    # FORMERLY_REJECTED (parametric_list).
    # Field updates moved to test_proof_to_lean_update_field.py's
    # FORMERLY_REJECTED (recursive_update).
    # Arrays of a recursive datatype moved to
    # test_proof_to_lean_array_datatype.py's FORMERLY_REJECTED; a recursive
    # datatype with an array field stays rejected.
    "(declare-datatypes ((T 0)) (((leaf) (node (kids (Array Int T))))))\n(declare-const t T)\n"
    "(assert (= t (node ((as const (Array Int T)) t))))": "unsupported sort",
}


def _fragment(source):
    """The fragment the frontend gives source, or qf_uflia where it rejects it (the base)."""
    try:
        return proof_certificate.parse_assertions(source, z3.Context(), integer=True)[1]
    except proof_certificate.ProofExportError:
        return "qf_uflia"


def _unit_datatype_refutation(source, declarations, nodes, assertion, literal):
    """A certificate of source refuting its one assertion (node `assertion`) by one datatype th-lemma
    whose clause is the single node `literal` (the negation of the assertion), and a unit resolution."""
    count = len(declarations)
    declarations = declarations + [
        _declaration(z3.Z3_OP_PR_ASSERTED, "asserted", ["Bool"], "Proof"),
        _declaration(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], "Proof", ["datatype"]),
        _declaration(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", ["Proof", "Proof", "Bool"], "Proof"),
        _declaration(z3.Z3_OP_FALSE, "false", [], "Bool"),
    ]
    first = len(nodes)
    nodes = nodes + [_node(count + 1, [literal]), _node(count, [assertion]), _node(count + 3),
                     _node(count + 2, [first, first + 1, first + 2])]
    return dict(_metadata(), fragment=_fragment(source), declarations=declarations, nodes=nodes,
                assertions=[assertion], proof=first + 3, source_smt2=source,
                rule_counts={"asserted": 1, "th-lemma": 1, "unit-resolution": 1})


# Satisfiable inputs, each with a certificate whose one datatype lemma is
# false in some model. An acyclicity field stated for every value rather
# than for values built by a constructor (a depth that every accessor
# lowers, say) proves these lemmas, and Lean would refute the input.
TAIL_MAY_BE_ITSELF = _LIST + "(declare-const x IntList)\n(assert (= x (tl x)))\n(check-sat)\n"  # x = nil
NO_CYCLE = _LIST + ("(declare-const x IntList)\n(declare-const y IntList)\n(declare-const a Int)\n"
                    "(assert (= x (cons a y)))\n(check-sat)\n")  # y = nil
TAIL_MAY_BE_DEEPER = _LIST + ("(declare-const x IntList)\n(declare-const a Int)\n"
                              "(assert (= (tl x) (cons a x)))\n(check-sat)\n")  # x = nil, (tl nil) = (cons a nil)


def tail_may_be_itself_certificate():
    """(not (= x (tl x))) as a datatype lemma: false for x = nil when (tl nil) is nil."""
    D, N, U = _declaration, _node, z3.Z3_OP_UNINTERPRETED
    declarations = [D(U, "x", [], "IntList"), D(z3.Z3_OP_DT_ACCESSOR, "tl", ["IntList"], "IntList"),
                    D(z3.Z3_OP_EQ, "=", ["IntList", "IntList"], "Bool"), D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool")]
    nodes = [N(0), N(1, [0]), N(2, [0, 1]), N(3, [2])]
    return _unit_datatype_refutation(TAIL_MAY_BE_ITSELF, declarations, nodes, 2, 3)


def no_cycle_certificate():
    """(not (= x (cons a y))) as a datatype lemma: false for y = nil."""
    D, N, U = _declaration, _node, z3.Z3_OP_UNINTERPRETED
    declarations = [D(U, "x", [], "IntList"), D(U, "a", [], "Int"), D(U, "y", [], "IntList"),
                    D(z3.Z3_OP_DT_CONSTRUCTOR, "cons", ["Int", "IntList"], "IntList"),
                    D(z3.Z3_OP_EQ, "=", ["IntList", "IntList"], "Bool"), D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool")]
    nodes = [N(0), N(1), N(2), N(3, [1, 2]), N(4, [0, 3]), N(5, [4])]
    return _unit_datatype_refutation(NO_CYCLE, declarations, nodes, 4, 5)


def tail_may_be_deeper_certificate():
    """(not (= (tl x) (cons a x))) as a datatype lemma: false for x = nil when (tl nil) is (cons a nil)."""
    D, N, U = _declaration, _node, z3.Z3_OP_UNINTERPRETED
    declarations = [D(U, "x", [], "IntList"), D(z3.Z3_OP_DT_ACCESSOR, "tl", ["IntList"], "IntList"),
                    D(U, "a", [], "Int"), D(z3.Z3_OP_DT_CONSTRUCTOR, "cons", ["Int", "IntList"], "IntList"),
                    D(z3.Z3_OP_EQ, "=", ["IntList", "IntList"], "Bool"), D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool")]
    nodes = [N(0), N(1, [0]), N(2), N(3, [2, 0]), N(4, [1, 3]), N(5, [4])]
    return _unit_datatype_refutation(TAIL_MAY_BE_DEEPER, declarations, nodes, 4, 5)


OCCURS_WITH_A_VARIABLE = _LIST + ("(declare-const x IntList)\n(declare-const a Int)\n"
                                  "(assert (= x (cons a x)))\n(check-sat)\n")  # unsat


def occurs_check_certificate():
    """(not (= x (cons a x))) as a datatype lemma: the occurs check, true of every model."""
    D, N, U = _declaration, _node, z3.Z3_OP_UNINTERPRETED
    declarations = [D(U, "x", [], "IntList"), D(U, "a", [], "Int"),
                    D(z3.Z3_OP_DT_CONSTRUCTOR, "cons", ["Int", "IntList"], "IntList"),
                    D(z3.Z3_OP_EQ, "=", ["IntList", "IntList"], "Bool"), D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool")]
    nodes = [N(0), N(1), N(2, [1, 0]), N(3, [0, 2]), N(4, [3])]
    return _unit_datatype_refutation(OCCURS_WITH_A_VARIABLE, declarations, nodes, 3, 4)


class TestRecursiveDatatypeExport(unittest.TestCase):
    """The frontend and its classification, without Lean."""

    def test_recursive_datatypes_are_sorts_of_the_uf_fragments(self):
        for name, fragment in FRAGMENTS.items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(RECURSIVE_INPUTS[name], z3.Context(), integer=True)
                self.assertEqual(found, fragment)

    def test_every_documented_input_is_accepted_by_the_frontend(self):
        for name, source in dict(RECURSIVE_INPUTS, **FORMERLY_REJECTED).items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
                self.assertIn(found, ("qf_uf", "qf_uflia", "qf_uflra", "qf_uflira"))

    def test_array_fields_of_recursive_datatypes_stay_rejected(self):
        for source, message in STILL_REJECTED.items():
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_certificate.parse_assertions(source + "\n(check-sat)\n", z3.Context(), integer=True)

    def test_the_legacy_core_rejects_recursive_datatypes_explicitly(self):
        for name in ("occurs_check", "lists_over_a_sort"):
            with self.subTest(name=name):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "through the clause log only"):
                    proof_certificate.export_certificate(RECURSIVE_INPUTS[name])


class TestRecursiveDatatypeValidation(unittest.TestCase):
    """The certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_occurs_checks_are_datatype_lemmas(self):
        # The cycle is refuted by the datatype solver's occurs check, which
        # the certificate keeps as a datatype th-lemma (not a trusted step).
        for name in ("occurs_check", "two_step_cycle", "mutual_cycle", "tree_occurs_in_a_subtree"):
            with self.subTest(name=name):
                certificate = proof_certificate.export_clause_log_certificate(RECURSIVE_INPUTS[name])
                self.assertIn("datatype", _hints(certificate))
                self.assertNotIn("smt", _hints(certificate))


class TestRecursiveDatatypeLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def _verify_all(self, inputs):
        certificates = {}
        for name, source in inputs.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = proof_certificate.export_clause_log_certificate(source)
        lean_test_support.prefetch((inputs[name], certificate) for name, certificate in certificates.items())
        hints = set()
        for name, certificate in certificates.items():
            with self.subTest(name=name, stage="lean"):
                hints |= _hints(_check_in_lean(self, inputs[name], certificate=certificate))
        self.assertEqual(set(certificates), set(inputs))
        return hints

    def test_documented_inputs_verify(self):
        self.assertIn("datatype", self._verify_all(RECURSIVE_INPUTS))

    def test_formerly_rejected_inputs_verify(self):
        self._verify_all(FORMERLY_REJECTED)


class TestRecursiveDatatypeSoundness(unittest.TestCase):
    """Hand-built certificates of satisfiable inputs: acyclicity holds of the values a constructor builds,
    not of what an accessor reads from a value another constructor built."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def _assert_never_published(self, source, certificate):
        """z3 finds source satisfiable; the reconstruction rejects the certificate explicitly or Lean rejects
        its text, and the command line exits nonzero without a traceback and writes nothing."""
        solver = z3.Solver()
        solver.from_string(source)
        self.assertEqual(solver.check(), z3.sat)
        try:
            text = proof_to_lean.reconstruct(source, json.loads(json.dumps(certificate)))
        except (proof_to_lean.ReconstructionError, proof_certificate.ProofExportError):
            text = None
        if text is not None:
            with tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / "tampered.lean"
                output.write_text(text)
                result = lean_test_support.run_check_lean(output)
            self.assertNotEqual(result.returncode, 0, "Lean accepted a refutation of a satisfiable input")
        with tempfile.TemporaryDirectory() as directory:
            smt2, bundle, lean = (Path(directory) / name for name in ("input.smt2", "input.json", "input.lean"))
            smt2.write_text(source)
            bundle.write_text(json.dumps(certificate))
            run = subprocess.run([sys.executable, str(_EXAMPLES / "proof_to_lean.py"), str(smt2), str(bundle),
                                  "-o", str(lean)], capture_output=True, text=True)
            self.assertNotEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertNotIn("Traceback", run.stderr)
            self.assertFalse(lean.exists())

    def test_a_tail_may_be_its_own_list(self):
        self._assert_never_published(TAIL_MAY_BE_ITSELF, tail_may_be_itself_certificate())

    def test_an_acyclic_list_is_not_refuted(self):
        self._assert_never_published(NO_CYCLE, no_cycle_certificate())

    def test_a_tail_may_contain_its_list(self):
        self._assert_never_published(TAIL_MAY_BE_DEEPER, tail_may_be_deeper_certificate())

    def test_the_same_shape_certifies_a_true_occurs_check(self):
        # Positive control for the three tests above: a certificate built the
        # same way, whose one datatype lemma (not (= x (cons a x))) is the
        # occurs check and true, reconstructs and checks in Lean. So those
        # certificates are well formed, and their rejection is about their
        # lemma, not their shape.
        _check_in_lean(self, OCCURS_WITH_A_VARIABLE, certificate=occurs_check_certificate())


if __name__ == "__main__":
    unittest.main()
