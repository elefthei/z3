############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for arrays whose elements are datatypes with fields (records,
# tagged unions, recursive datatypes, and instances of parametric ones), in
# the Lean reconstruction through the sat.smt clause log. Arrays of an
# enumeration are certified (test_proof_to_lean_enum.py, enum_acases:
# every read of an array constant is one of the constructors), and so are
# datatypes with fields (test_proof_to_lean_datatype.py and the files after
# it); an array of one is rejected by the frontend ("unsupported sort:
# Array(Int, Pair) (only arrays over uninterpreted sorts, Int, Real, Bool,
# and such arrays, and arrays of an enumeration)") although Z3 refutes these
# inputs at once with the array, datatype, euf, and farkas hints the
# pipeline reads. A read of such an array is a value of the datatype like
# any other: the datatype solver logs its eta (the read equals its
# constructor applied to its accessors) and the cases over its recognizers.
# Validation without Lean, and end-to-end checks that need the z3 executable
# and the pinned Lean toolchain.
############################################
import sys
from pathlib import Path
import unittest
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_datatype import _check_in_lean
from test_proof_to_lean_lia import _hints, _z3_available

_PAIR = "(declare-datatypes ((Pair 0)) (((mk (fst Int) (snd Int)))))\n"
_SHAPE = "(declare-datatypes ((Shape 0)) (((circle (radius Int)) (square (side Int)) (empty))))\n"
_LIST = "(declare-datatypes ((IntList 0)) (((nil) (cons (hd Int) (tl IntList)))))\n"
_OPTION = "(declare-datatypes ((Option 1)) ((par (T) ((none) (some (val T))))))\n"

# Documented inputs, all unsat (z3 answers at once).
ARRAY_DATATYPE_INPUTS = {
    # A record read back from the index it was stored at (the clause log
    # rewrites the read away).
    "read_of_a_store": _PAIR + "(declare-const a (Array Int Pair))\n(declare-const i Int)\n"
                               "(assert (not (= (fst (select (store a i (mk 1 2)) i)) 1)))\n(check-sat)\n",
    # A read at another index goes through the store (an array lemma), and
    # its field through the datatype's.
    "store_then_read_another_index": _PAIR + "(declare-const a (Array Int Pair))\n(declare-const i Int)\n"
                                             "(declare-const j Int)\n(assert (not (= i j)))\n"
                                             "(assert (= (select a j) (mk 3 4)))\n"
                                             "(assert (not (= (snd (select (store a i (mk 1 2)) j)) 4)))\n"
                                             "(check-sat)\n",
    # Every read is built by one of the constructors.
    "a_read_has_a_constructor": _SHAPE + "(declare-const a (Array Int Shape))\n"
                                         "(assert (not ((_ is circle) (select a 0))))\n"
                                         "(assert (not ((_ is square) (select a 0))))\n"
                                         "(assert (not (= (select a 0) empty)))\n(check-sat)\n",
    # Indices of an uninterpreted sort (qf_uf next to Int fields).
    "indices_of_a_sort": "(declare-sort U 0)\n" + _PAIR + "(declare-const a (Array U Pair))\n(declare-const x U)\n"
                         "(declare-const y U)\n(assert (= x y))\n"
                         "(assert (not (= (fst (select a x)) (fst (select a y)))))\n(check-sat)\n",
    # Equality of arrays of records.
    "store_of_its_own_read": _PAIR + "(declare-const a (Array Int Pair))\n(declare-const b (Array Int Pair))\n"
                                     "(assert (not (= a b)))\n(assert (= a (store b 0 (select b 0))))\n"
                                     "(check-sat)\n",
    # A recursive element sort: acyclicity of a read.
    "array_of_lists": _LIST + "(declare-const a (Array Int IntList))\n"
                              "(assert (= (select a 0) (cons 1 (select a 0))))\n(check-sat)\n",
    # An instance of a parametric datatype, with arithmetic over its field.
    "array_of_options": _OPTION + "(declare-const a (Array Int (Option Int)))\n(declare-const k Int)\n"
                                  "(assert (= (select a 1) (some k)))\n(assert (> (val (select a 1)) k))\n"
                                  "(check-sat)\n",
}

# Moved here from test_proof_to_lean_recursive.py's STILL_REJECTED, where it
# pinned "unsupported sort"; made unsat, it must now verify.
FORMERLY_REJECTED = {
    "read_of_an_array_of_lists": _LIST + "(declare-const a (Array Int IntList))\n(assert (= (select a 0) nil))\n"
                                         "(assert ((_ is cons) (select a 0)))\n(check-sat)\n",
}

FRAGMENTS = {
    "read_of_a_store": "qf_uflia",
    "indices_of_a_sort": "qf_uflia",
    "array_of_lists": "qf_uflia",
}


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestArrayDatatypeExport(unittest.TestCase):
    """The frontend and its classification, without Lean."""

    def test_arrays_of_datatypes_are_sorts_of_the_uf_fragments(self):
        for name, fragment in FRAGMENTS.items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(ARRAY_DATATYPE_INPUTS[name], z3.Context(),
                                                              integer=True)
                self.assertEqual(found, fragment)

    def test_every_documented_input_is_accepted_by_the_frontend(self):
        for name, source in dict(ARRAY_DATATYPE_INPUTS, **FORMERLY_REJECTED).items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
                self.assertIn(found, ("qf_uf", "qf_uflia", "qf_uflra", "qf_uflira"))

    def test_the_legacy_core_rejects_them_explicitly(self):
        # Arrays and datatypes are each certified through the clause log only.
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "through the clause log only"):
            proof_certificate.export_certificate(ARRAY_DATATYPE_INPUTS["store_then_read_another_index"])


class TestArrayDatatypeValidation(unittest.TestCase):
    """The certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_reads_rest_on_array_and_datatype_lemmas(self):
        certificate = _export(ARRAY_DATATYPE_INPUTS["store_then_read_another_index"])
        self.assertTrue({"array", "datatype"} <= _hints(certificate), _hints(certificate))
        for name in ("a_read_has_a_constructor", "array_of_lists"):
            with self.subTest(name=name):
                self.assertIn("datatype", _hints(_export(ARRAY_DATATYPE_INPUTS[name])))


class TestArrayDatatypeLeanIntegration(unittest.TestCase):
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
        self._verify_all(ARRAY_DATATYPE_INPUTS)

    def test_formerly_rejected_inputs_verify(self):
        self._verify_all(FORMERLY_REJECTED)


if __name__ == "__main__":
    unittest.main()
