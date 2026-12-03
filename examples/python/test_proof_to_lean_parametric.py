############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for parametric datatypes (declare-datatypes with par, SMT-LIB 2.5's
# parameter list, and Z3's predeclared (List T)) instantiated at sorts the
# UF fragments support, in the Lean reconstruction through the sat.smt
# clause log. Non-parametric datatypes, recursive ones included, are
# certified (test_proof_to_lean_datatype.py, test_proof_to_lean_recursive.py);
# a parametric one is rejected by the frontend ("parametric datatypes are
# not supported"), and Z3's (List Int), which z3py sees as an instance,
# passes the frontend and is rejected by the replay ("malformed datatype
# declaration in the clause log": the log declares the datatype generically,
# (declare-datatypes ((List 1)) ((par (k!00) ...))), and writes its terms at
# the instance, (define-const $8 (List Int) (insert 1 nil))). Every
# instance is a datatype of its own: (Option Int) and (Option Real) share
# constructor and accessor names but not their sorts, so the certificate
# and the Lean encoding must tell instances apart. Validation without Lean,
# and end-to-end checks that need the z3 executable and the pinned Lean
# toolchain.
############################################
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_datatype import _check_in_lean, _declaration, _metadata, _node
from test_proof_to_lean_lia import _hints, _z3_available

_PAIR = "(declare-datatypes ((Pair 2)) ((par (A B) ((mk (fst A) (snd B))))))\n"
_OPTION = "(declare-datatypes ((Option 1)) ((par (T) ((none) (some (val T))))))\n"
_STACK = "(declare-datatypes ((Stack 1)) ((par (T) ((empty) (push (top T) (rest (Stack T)))))))\n"

# Documented inputs, all unsat (z3 answers at once).
PARAMETRIC_INPUTS = {
    # Z3's predeclared (List T): (declare-datatypes ((List 1)) ((par (T)
    # ((nil) (insert (head T) (tail (List T))))))).
    "builtin_list_head": "(declare-const l (List Int))\n(assert (= l (insert 1 nil)))\n"
                         "(assert (not (= (head l) 1)))\n(check-sat)\n",
    "builtin_list_occurs_check": "(declare-const l (List Int))\n(assert (= l (insert 1 l)))\n(check-sat)\n",
    # One instance of a two-parameter record.
    "pair_of_ints": _PAIR + "(declare-const p (Pair Int Int))\n(declare-const q (Pair Int Int))\n(assert (= p q))\n"
                            "(assert (not (= (fst p) (fst q))))\n(check-sat)\n",
    # Two instances of one datatype, the fields read across them.
    "two_pair_instances": _PAIR + "(declare-const p (Pair Int Bool))\n(declare-const q (Pair Bool Int))\n"
                                  "(assert (= (fst p) (snd q)))\n(assert (= (snd p) (fst q)))\n(assert (snd p))\n"
                                  "(assert (not (fst q)))\n(check-sat)\n",
    # A nullary constructor qualified by its instance.
    "option_some_is_not_none": _OPTION + "(declare-const o (Option Int))\n(assert ((_ is some) o))\n"
                                         "(assert (= o (as none (Option Int))))\n(check-sat)\n",
    "option_value": _OPTION + "(declare-const o (Option Int))\n(declare-const k Int)\n(assert (= o (some k)))\n"
                              "(assert (> (val o) k))\n(check-sat)\n",
    # An instance at an uninterpreted sort (qf_uf).
    "option_of_a_sort": "(declare-sort U 0)\n" + _OPTION + "(declare-const o (Option U))\n(declare-const a U)\n"
                        "(declare-const b U)\n(assert (= o (some a)))\n(assert (= o (some b)))\n"
                        "(assert (not (= a b)))\n(check-sat)\n",
    # Two instances whose accessors share the name val.
    "two_option_instances": _OPTION + "(declare-const o (Option Int))\n(declare-const r (Option Real))\n"
                                      "(assert (= o (some 1)))\n(assert (= r (some 2.5)))\n"
                                      "(assert (> (val o) (to_int (val r))))\n(check-sat)\n",
    # A recursive parametric datatype: acyclicity at the instance.
    "parametric_stack_occurs_check": _STACK + "(declare-const s (Stack Int))\n(assert (= s (push 1 (push 2 s))))\n"
                                              "(check-sat)\n",
    # An instance whose parameter is an instance.
    "nested_instances": _OPTION + _PAIR + "(declare-const p (Pair (Option Int) Int))\n"
                                          "(assert (= (fst p) (some (snd p))))\n"
                                          "(assert (not (= (val (fst p)) (snd p))))\n(check-sat)\n",
}

# Moved here from the rejection lists of test_proof_to_lean_enum.py
# (test_other_datatypes_are_rejected), test_proof_to_lean_datatype.py
# (STILL_REJECTED), and test_proof_to_lean_recursive.py (STILL_REJECTED),
# where they pinned "parametric datatypes are not supported"; made unsat,
# they must now verify.
FORMERLY_REJECTED = {
    "parametric_enumeration": "(declare-datatypes ((E 1)) ((par (T) ((e1) (e2)))))\n(declare-const x (E Int))\n"
                              "(assert (not (= x (as e1 (E Int)))))\n(assert (not (= x (as e2 (E Int)))))\n"
                              "(check-sat)\n",
    # SMT-LIB 2.5 lists the parameters first, without par.
    "parameters_first": "(declare-datatypes (T) ((E A B)))\n(declare-const x (E Int))\n"
                        "(assert (= x (as A (E Int))))\n(assert (= x (as B (E Int))))\n(check-sat)\n",
    "parametric_record": "(declare-datatypes ((E 1)) ((par (T) ((e1 (val T)) (e2)))))\n(declare-const x (E Int))\n"
                         "(assert (= x (e1 3)))\n(assert (not (= (val x) 3)))\n(check-sat)\n",
    "parametric_list": "(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))\n"
                       "(declare-const x (L Int))\n(assert (= x (cons 1 x)))\n(check-sat)\n",
}

FRAGMENTS = {
    "pair_of_ints": "qf_uflia",
    "option_of_a_sort": "qf_uf",
    "builtin_list_head": "qf_uflia",
}

# Still outside the fragment, with the reason named.
STILL_REJECTED = {
    # An instance at a sort no fragment supports.
    _OPTION + "(declare-const o (Option (_ BitVec 4)))\n(assert (= o (some #x1)))": "unsupported sort",
    _OPTION + "(declare-const o (Option Int))\n(assert (= o ((_ update-field val) o 3)))":
        "datatype field updates are not supported",
}


class TestParametricExport(unittest.TestCase):
    """The frontend and its classification, without Lean."""

    def test_instances_are_sorts_of_the_uf_fragments(self):
        for name, fragment in FRAGMENTS.items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(PARAMETRIC_INPUTS[name], z3.Context(), integer=True)
                self.assertEqual(found, fragment)

    def test_every_documented_input_is_accepted_by_the_frontend(self):
        for name, source in dict(PARAMETRIC_INPUTS, **FORMERLY_REJECTED).items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
                self.assertIn(found, ("qf_uf", "qf_uflia", "qf_uflra", "qf_uflira"))

    def test_unsupported_instances_and_field_updates_stay_rejected(self):
        for source, message in STILL_REJECTED.items():
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_certificate.parse_assertions(source + "\n(check-sat)\n", z3.Context(), integer=True)

    def test_the_legacy_core_rejects_instances_explicitly(self):
        for name in ("pair_of_ints", "builtin_list_head"):
            with self.subTest(name=name):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "through the clause log only"):
                    proof_certificate.export_certificate(PARAMETRIC_INPUTS[name])


class TestParametricValidation(unittest.TestCase):
    """The certificates and the reconstructor's checks, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_instances_keep_their_own_declarations(self):
        # (val o) over (Option Int) and (val r) over (Option Real) are two
        # accessors: two declarations, of different sorts.
        certificate = proof_certificate.export_clause_log_certificate(PARAMETRIC_INPUTS["two_option_instances"])
        accessors = [d for d in certificate["declarations"]
                     if d["kind"] == z3.Z3_OP_DT_ACCESSOR and d["name"] == "val"]
        self.assertEqual(len(accessors), 2, accessors)
        self.assertNotEqual((accessors[0]["domain"], accessors[0]["range"]),
                            (accessors[1]["domain"], accessors[1]["range"]))
        self.assertIn("datatype", _hints(certificate))

    def test_swapped_instances_are_never_published(self):
        # Exchanging the instances of the two val accessors makes the
        # certificate's terms ill-sorted or its assertions another input's.
        source = PARAMETRIC_INPUTS["two_option_instances"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        indices = [index for index, d in enumerate(certificate["declarations"])
                   if d["kind"] == z3.Z3_OP_DT_ACCESSOR and d["name"] == "val"]
        self.assertEqual(len(indices), 2)
        tampered = copy.deepcopy(certificate)
        first, second = (tampered["declarations"][index] for index in indices)
        for key in ("domain", "range"):
            first[key], second[key] = second[key], first[key]
        _assert_never_published(self, source, tampered)

    def test_an_instance_cannot_change_its_parameter(self):
        # A constructor of (Option Int) relabelled to another instance.
        source = PARAMETRIC_INPUTS["option_value"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        constructors = [index for index, d in enumerate(certificate["declarations"])
                        if d["kind"] == z3.Z3_OP_DT_CONSTRUCTOR and d["name"] == "some"]
        self.assertTrue(constructors)
        tampered = copy.deepcopy(certificate)
        declaration = tampered["declarations"][constructors[0]]
        declaration["domain"] = ["Real"]
        declaration["range"] = declaration["range"].replace("Int", "Real")
        _assert_never_published(self, source, tampered)


def _assert_never_published(test, source, certificate):
    """The reconstruction rejects the certificate explicitly or Lean rejects its text; the command line
    exits nonzero without a traceback and writes nothing."""
    try:
        text = proof_to_lean.reconstruct(source, copy.deepcopy(certificate))
    except (proof_to_lean.ReconstructionError, proof_certificate.ProofExportError):
        text = None
    if text is not None:
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "tampered.lean"
            output.write_text(text)
            result = lean_test_support.run_check_lean(output)
        test.assertNotEqual(result.returncode, 0, "Lean accepted a tampered certificate")
    with tempfile.TemporaryDirectory() as directory:
        smt2, bundle, lean = (Path(directory) / name for name in ("input.smt2", "input.json", "input.lean"))
        smt2.write_text(source)
        bundle.write_text(json.dumps(certificate))
        run = subprocess.run([sys.executable, str(_EXAMPLES / "proof_to_lean.py"), str(smt2), str(bundle),
                              "-o", str(lean)], capture_output=True, text=True)
        test.assertNotEqual(run.returncode, 0, run.stdout + run.stderr)
        test.assertNotIn("Traceback", run.stderr)
        test.assertFalse(lean.exists())


# A satisfiable input (z3: o1 = (some false), o2 = (some true), o3 = none)
# in which a datatype of the input is named like the certificate's name of
# an instance: a two-valued enumeration quoted as |(Option Bool)|, reached
# only as a field of W. The
# dropped round 7 (iter-007 review) named an instance by its sort
# expression and merged the two sorts: the enumeration's cases applied to
# o1, o2, o3, and a certificate whose one datatype lemma is the pigeonhole
# (or (= o1 o2) (= o1 o3) (= o2 o3)) checked in Lean and was published.
_CLASH = """(declare-datatypes ((Option 1)) ((par (T) ((none) (some (val T))))))
(declare-const x W)
(declare-const o1 (Option Bool))
(declare-const o2 (Option Bool))
(declare-const o3 (Option Bool))
(assert (= x x))
(assert (not (= o1 o2)))
(assert (not (= o1 o3)))
(assert (not (= o2 o3)))
(check-sat)
"""


def _instance_name():
    """The certificate's name of (Option Bool): the range of o's declaration in a genuine certificate, or
    the sort expression where the exporter rejects instances (the base)."""
    source = _OPTION + "(declare-const o (Option Bool))\n(assert (= o (as none (Option Bool))))\n" \
                       "(assert ((_ is some) o))\n(check-sat)\n"
    try:
        certificate = proof_certificate.export_clause_log_certificate(source)
    except proof_certificate.ProofExportError:
        return "(Option Bool)"
    return next(d["range"] for d in certificate["declarations"] if d["name"] == "o" and not d["domain"])


def clash_source(name):
    """_CLASH with a two-valued enumeration of the certificate name name declared before it, a field of the
    record W and never a term of the input."""
    quoted = "|%s|" % name
    return ("(declare-datatypes ((%s 0)) (((a) (b))))\n" % quoted
            + "(declare-datatypes ((W 0)) (((w (f %s)))))\n" % quoted + _CLASH)


def clash_certificate(source, name):
    """A certificate of a clash_source refuting it by the pigeonhole datatype lemma over o1, o2, o3."""
    D, N, U = _declaration, _node, z3.Z3_OP_UNINTERPRETED
    declarations = [D(U, "x", [], "W"), D(U, "o1", [], name), D(U, "o2", [], name), D(U, "o3", [], name),
                    D(z3.Z3_OP_EQ, "=", ["W", "W"], "Bool"), D(z3.Z3_OP_EQ, "=", [name, name], "Bool"),
                    D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool"), D(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool"),
                    D(z3.Z3_OP_PR_ASSERTED, "asserted", ["Bool"], "Proof"),
                    D(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], "Proof", ["datatype"]),
                    D(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", ["Proof"] * 4 + ["Bool"], "Proof"),
                    D(z3.Z3_OP_FALSE, "false", [], "Bool")]
    nodes = [N(0), N(1), N(2), N(3), N(4, [0, 0]),
             N(5, [1, 2]), N(5, [1, 3]), N(5, [2, 3]),  # 5, 6, 7: the three equalities
             N(6, [5]), N(6, [6]), N(6, [7]),  # 8, 9, 10: the assertions
             N(7, [5, 6, 7]), N(9, [11]),  # 11 the pigeonhole clause, 12 its lemma
             N(8, [8]), N(8, [9]), N(8, [10]), N(11),
             N(10, [12, 13, 14, 15, 16])]
    return dict(_metadata(), fragment="qf_uf", declarations=declarations, nodes=nodes, assertions=[4, 8, 9, 10],
                proof=17, source_smt2=source, rule_counts={"asserted": 3, "th-lemma": 1, "unit-resolution": 1})




class TestParametricSortNames(unittest.TestCase):
    """The certificate's name of a sort belongs to that sort alone (iter-007 review: an instance and a quoted
    datatype of the same name were merged, and Lean refuted a satisfiable input)."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")
        cls.name = _instance_name()

    def _assert_satisfiable(self, source):
        solver = z3.Solver()
        solver.from_string(source)
        self.assertEqual(solver.check(), z3.sat)

    def test_a_quoted_enumeration_cannot_pose_as_an_instance(self):
        source = clash_source(self.name)
        self._assert_satisfiable(source)
        _assert_never_published(self, source, clash_certificate(source, self.name))

    def test_the_reconstructor_rejects_a_name_shared_by_two_sorts(self):
        # The reconstructor's own guard, with the frontend's name check
        # (proof_certificate._require_sort_name, which rejects the quoted
        # name first) patched out: two different sorts of the input with one
        # certificate name are an explicit ReconstructionError (iter-008
        # review), not one encoding for both.
        source = clash_source(self.name)
        certificate = clash_certificate(source, self.name)
        with mock.patch.object(proof_certificate, "_require_sort_name", lambda *arguments, **keywords: None,
                               create=True):
            with self.assertRaises(proof_to_lean.ReconstructionError):
                proof_to_lean.reconstruct(source, copy.deepcopy(certificate))

    def test_an_instance_renamed_throughout_is_never_published(self):
        # Every (Option Int) of two_option_instances' certificate written as
        # its (Option Real): the terms stay well sorted among themselves.
        source = PARAMETRIC_INPUTS["two_option_instances"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        names = {d["name"]: d["range"] for d in certificate["declarations"] if not d["domain"]}
        integer, real = names["o"], names["r"]
        self.assertNotEqual(integer, real)
        tampered = copy.deepcopy(certificate)
        for declaration in tampered["declarations"]:
            declaration["domain"] = [real if sort == integer else sort for sort in declaration["domain"]]
            if declaration["range"] == integer:
                declaration["range"] = real
        _assert_never_published(self, source, tampered)


class TestParametricLeanIntegration(unittest.TestCase):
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
        self.assertIn("datatype", self._verify_all(PARAMETRIC_INPUTS))

    def test_formerly_rejected_inputs_verify(self):
        self._verify_all(FORMERLY_REJECTED)


if __name__ == "__main__":
    unittest.main()
