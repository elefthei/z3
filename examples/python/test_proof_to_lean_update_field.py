############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for datatype field updates, ((_ update-field a) x v), in the Lean
# reconstruction through the sat.smt clause log. SMT-LIB defines the update
# of field a of constructor c as c applied to x's fields with a's replaced
# by v when x is built by c, and as x itself otherwise. Datatypes with
# fields (records, recursive and parametric ones) are certified; an update
# is rejected by the frontend ("datatype field updates are not supported")
# although Z3 refutes these inputs at once. Its clause log either rewrites
# the update away before the search (on a constructor term, or read
# through an accessor) or keeps the term and justifies it with datatype
# hints of the update's axioms:
#   (or (not ((_ is c) x)) (= (a (upd x v)) v))          the field is v
#   (or (not ((_ is c) x)) (= (b (upd x v)) (b x)))      the others stay
#   (or (not ((_ is c) x)) ((_ is c) (upd x v)))         the constructor stays
#   (or ((_ is c) x) (= (upd x v) x))                    another constructor: x
# Validation without Lean, end-to-end checks that need the z3 executable
# and the pinned Lean toolchain, and hand-built certificates of satisfiable
# inputs that must never be published.
############################################
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
import proof_to_lean
from test_proof_to_lean_datatype import _check_in_lean, _declaration, _node
from test_proof_to_lean_lia import _hints, _z3_available
from test_proof_to_lean_recursive import _unit_datatype_refutation

_PAIR = "(declare-datatypes ((Pair 0)) (((mk (fst Int) (snd Int)))))\n"
_SHAPE = "(declare-datatypes ((Shape 0)) (((circle (radius Int)) (square (side Int)) (empty))))\n"
_LIST = "(declare-datatypes ((IntList 0)) (((nil) (cons (hd Int) (tl IntList)))))\n"
_OPTION = "(declare-datatypes ((Option 1)) ((par (T) ((none) (some (val T))))))\n"

# Documented inputs, all unsat (z3 answers at once).
UPDATE_INPUTS = {
    # Rewritten away before the search (the clause log has no update).
    "update_reads_back": _PAIR + "(declare-const p Pair)\n(declare-const k Int)\n"
                                 "(assert (not (= (fst ((_ update-field fst) p k)) k)))\n(check-sat)\n",
    "update_keeps_the_other_field": _PAIR + "(declare-const p Pair)\n(declare-const k Int)\n"
                                            "(assert (not (= (snd ((_ update-field fst) p k)) (snd p))))\n"
                                            "(check-sat)\n",
    "update_keeps_the_constructor": _SHAPE + "(declare-const x Shape)\n(assert ((_ is circle) x))\n"
                                             "(assert (not ((_ is circle) ((_ update-field radius) x 7))))\n"
                                             "(check-sat)\n",
    # Kept as terms and justified by the update's datatype axioms.
    "update_of_a_constant": _PAIR + "(declare-const p Pair)\n(declare-const q Pair)\n"
                                    "(assert (= q ((_ update-field snd) p 5)))\n"
                                    "(assert (= (fst q) (+ (fst p) 1)))\n(check-sat)\n",
    "update_with_arithmetic": _PAIR + "(declare-const p Pair)\n(declare-const q Pair)\n"
                                      "(assert (= q ((_ update-field fst) p (+ (fst p) (snd p)))))\n"
                                      "(assert (> (snd p) 0))\n(assert (<= (fst q) (fst p)))\n(check-sat)\n",
    "update_twice": _PAIR + "(declare-const p Pair)\n(assert (not (= ((_ update-field fst) "
                            "((_ update-field fst) p 1) 2) ((_ update-field fst) p 2))))\n(check-sat)\n",
    # On another constructor the update is the value itself.
    "update_on_another_constructor": _SHAPE + "(declare-const x Shape)\n(assert ((_ is square) x))\n"
                                              "(assert (not (= ((_ update-field radius) x 3) x)))\n(check-sat)\n",
    "update_on_its_constructor": _SHAPE + "(declare-const x Shape)\n(declare-const r Int)\n"
                                          "(assert ((_ is circle) x))\n"
                                          "(assert (not (= (radius ((_ update-field radius) x r)) r)))\n"
                                          "(check-sat)\n",
    # A recursive datatype: the head of a cons.
    "update_of_a_list_head": _LIST + "(declare-const l IntList)\n(assert ((_ is cons) l))\n"
                                     "(assert (= ((_ update-field hd) l 3) l))\n(assert (not (= (hd l) 3)))\n"
                                     "(check-sat)\n",
    # An instance of a parametric datatype.
    "update_of_an_instance": _OPTION + "(declare-const o (Option Int))\n(assert ((_ is some) o))\n"
                                       "(assert (= o ((_ update-field val) o 3)))\n(assert (not (= (val o) 3)))\n"
                                       "(check-sat)\n",
}

# Moved here from the rejection lists of test_proof_to_lean_recursive.py and
# test_proof_to_lean_parametric.py (STILL_REJECTED), where they pinned
# "datatype field updates are not supported"; their satisfiable assertion
# completed to an unsat input, they must now verify.
FORMERLY_REJECTED = {
    "recursive_update": _LIST + "(declare-const x IntList)\n(assert (= x ((_ update-field hd) x 3)))\n"
                                "(assert ((_ is cons) x))\n(assert (> (hd x) 3))\n(check-sat)\n",
    "parametric_update": _OPTION + "(declare-const o (Option Int))\n(assert (= o ((_ update-field val) o 3)))\n"
                                   "(assert ((_ is some) o))\n(assert (< (val o) 3))\n(check-sat)\n",
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


def _update_declaration():
    """The declaration of ((_ update-field radius) : Shape Int -> Shape) as the exporter writes it: read from
    a genuine certificate, or the shape of the other datatype declarations where the exporter rejects
    updates (the base)."""
    try:
        certificate = _export(UPDATE_INPUTS["update_on_its_constructor"])
    except proof_certificate.ProofExportError:
        return _declaration(z3.Z3_OP_DT_UPDATE_FIELD, "update-field", ["Shape", "Int"], "Shape", ["radius"])
    return copy.deepcopy(next(d for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_DT_UPDATE_FIELD))


def _shape_declarations(constants, symbols):
    """The declarations of a hand-built certificate, exactly those its nodes use (the reconstructor rejects
    an unused one): the constants (name, sort), then the symbols named among circle, radius, update,
    int_eq, shape_eq, and not. Returns the declarations and the index of each name."""
    D, U = _declaration, z3.Z3_OP_UNINTERPRETED
    known = {"circle": lambda: D(z3.Z3_OP_DT_CONSTRUCTOR, "circle", ["Int"], "Shape"),
             "radius": lambda: D(z3.Z3_OP_DT_ACCESSOR, "radius", ["Shape"], "Int"),
             "update": _update_declaration,
             "int_eq": lambda: D(z3.Z3_OP_EQ, "=", ["Int", "Int"], "Bool"),
             "shape_eq": lambda: D(z3.Z3_OP_EQ, "=", ["Shape", "Shape"], "Bool"),
             "not": lambda: D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool")}
    declarations = [D(U, name, [], sort) for name, sort in constants] + [known[symbol]() for symbol in symbols]
    names = [name for name, _ in constants] + list(symbols)
    return declarations, {name: index for index, name in enumerate(names)}


# Satisfiable inputs with a certificate whose one datatype lemma is false in
# some model: an encoding that writes v into the field whatever the
# constructor, or that leaves every value unchanged, proves them.
FIELD_OF_ANOTHER_CONSTRUCTOR = _SHAPE + ("(declare-const x Shape)\n(declare-const k Int)\n"
                                         "(assert (not (= (radius ((_ update-field radius) x k)) k)))\n"
                                         "(check-sat)\n")  # x = (square 0), (radius x) = 1, k = 0
UPDATE_CHANGES_ITS_VALUE = _SHAPE + ("(declare-const x Shape)\n(declare-const k Int)\n"
                                     "(assert (not (= ((_ update-field radius) x k) x)))\n"
                                     "(check-sat)\n")  # x = (circle 0), k = 1
# The positive control: the same shape of certificate with a true lemma.
UPDATE_OF_A_CIRCLE = _SHAPE + ("(declare-const r Int)\n(declare-const k Int)\n"
                               "(assert (not (= (radius ((_ update-field radius) (circle r) k)) k)))\n"
                               "(check-sat)\n")  # unsat


def field_of_another_constructor_certificate():
    """(= (radius ((_ update-field radius) x k)) k) as a datatype lemma: false when x is a square."""
    declarations, d = _shape_declarations([("x", "Shape"), ("k", "Int")], ["radius", "update", "int_eq", "not"])
    N = _node
    nodes = [N(d["x"]), N(d["k"]), N(d["update"], [0, 1]), N(d["radius"], [2]), N(d["int_eq"], [3, 1]),
             N(d["not"], [4])]
    return _unit_datatype_refutation(FIELD_OF_ANOTHER_CONSTRUCTOR, declarations, nodes, 5, 4)


def update_changes_its_value_certificate():
    """(= ((_ update-field radius) x k) x) as a datatype lemma: false when x is a circle of another radius."""
    declarations, d = _shape_declarations([("x", "Shape"), ("k", "Int")], ["update", "shape_eq", "not"])
    N = _node
    nodes = [N(d["x"]), N(d["k"]), N(d["update"], [0, 1]), N(d["shape_eq"], [2, 0]), N(d["not"], [3])]
    return _unit_datatype_refutation(UPDATE_CHANGES_ITS_VALUE, declarations, nodes, 4, 3)


def update_of_a_circle_certificate():
    """(= (radius ((_ update-field radius) (circle r) k)) k) as a datatype lemma: true."""
    declarations, d = _shape_declarations([("r", "Int"), ("k", "Int")],
                                          ["circle", "radius", "update", "int_eq", "not"])
    N = _node
    nodes = [N(d["r"]), N(d["k"]), N(d["circle"], [0]), N(d["update"], [2, 1]), N(d["radius"], [3]),
             N(d["int_eq"], [4, 1]), N(d["not"], [5])]
    return _unit_datatype_refutation(UPDATE_OF_A_CIRCLE, declarations, nodes, 6, 5)


class TestFieldUpdateExport(unittest.TestCase):
    """The frontend, without Lean."""

    def test_field_updates_are_accepted(self):
        for name, source in dict(UPDATE_INPUTS, **FORMERLY_REJECTED).items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
                self.assertIn(found, ("qf_uf", "qf_uflia", "qf_uflra", "qf_uflira"))

    def test_the_legacy_core_rejects_field_updates_explicitly(self):
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "through the clause log only"):
            proof_certificate.export_certificate(UPDATE_INPUTS["update_of_a_constant"])


class TestFieldUpdateValidation(unittest.TestCase):
    """The certificates and the reconstructor's checks, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_updates_kept_as_terms_rest_on_datatype_lemmas(self):
        for name in ("update_of_a_constant", "update_on_another_constructor", "update_of_a_list_head"):
            with self.subTest(name=name):
                certificate = _export(UPDATE_INPUTS[name])
                self.assertIn("datatype", _hints(certificate))
                updates = [d for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_DT_UPDATE_FIELD]
                self.assertTrue(updates, "the certificate has no update")

    def test_an_update_cannot_name_another_field(self):
        # The update's field is checked against the input: radius renamed
        # side changes an assertion, or names a field of another constructor.
        source = UPDATE_INPUTS["update_on_another_constructor"]
        certificate = _export(source)
        tampered = copy.deepcopy(certificate)
        updates = [d for d in tampered["declarations"] if d["kind"] == z3.Z3_OP_DT_UPDATE_FIELD]
        self.assertTrue(updates)
        for declaration in updates:
            declaration["parameters"] = [("side" if parameter == "radius" else parameter)
                                         for parameter in declaration["parameters"]]
            if declaration["name"] != "update-field":
                declaration["name"] = declaration["name"].replace("radius", "side")
        self.assertNotEqual(tampered, certificate)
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
        test.assertNotEqual(result.returncode, 0, "Lean accepted a false certificate")
    with tempfile.TemporaryDirectory() as directory:
        smt2, bundle, lean = (Path(directory) / name for name in ("input.smt2", "input.json", "input.lean"))
        smt2.write_text(source)
        bundle.write_text(json.dumps(certificate))
        run = subprocess.run([sys.executable, str(_EXAMPLES / "proof_to_lean.py"), str(smt2), str(bundle),
                              "-o", str(lean)], capture_output=True, text=True)
        test.assertNotEqual(run.returncode, 0, run.stdout + run.stderr)
        test.assertNotIn("Traceback", run.stderr)
        test.assertFalse(lean.exists())


class TestFieldUpdateSoundness(unittest.TestCase):
    """Hand-built certificates: an update writes its field only on its own constructor, and changes it."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def _assert_satisfiable(self, source):
        solver = z3.Solver()
        solver.from_string(source)
        self.assertEqual(solver.check(), z3.sat)

    def test_the_field_of_another_constructor_is_not_written(self):
        self._assert_satisfiable(FIELD_OF_ANOTHER_CONSTRUCTOR)
        _assert_never_published(self, FIELD_OF_ANOTHER_CONSTRUCTOR, field_of_another_constructor_certificate())

    def test_an_update_may_change_its_value(self):
        self._assert_satisfiable(UPDATE_CHANGES_ITS_VALUE)
        _assert_never_published(self, UPDATE_CHANGES_ITS_VALUE, update_changes_its_value_certificate())

    def test_the_same_shape_certifies_a_true_update_lemma(self):
        # Positive control: built the same way, with the true lemma for a
        # circle, the certificate verifies. So the two above are rejected
        # for their lemma, not their shape.
        _check_in_lean(self, UPDATE_OF_A_CIRCLE, certificate=update_of_a_circle_certificate())


class TestFieldUpdateLeanIntegration(unittest.TestCase):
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
        lean_test_support.prefetch((inputs[name], certificate) for name, certificate in certificates.items())
        for name, certificate in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, inputs[name], certificate=certificate)
        self.assertEqual(set(certificates), set(inputs))

    def test_documented_inputs_verify(self):
        self._verify_all(UPDATE_INPUTS)

    def test_formerly_rejected_inputs_verify(self):
        self._verify_all(FORMERLY_REJECTED)


if __name__ == "__main__":
    unittest.main()
