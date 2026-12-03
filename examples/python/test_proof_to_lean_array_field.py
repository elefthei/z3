############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for datatypes whose fields are arrays (a memory as a record of an
# array and a size, a program state with a heap, a tagged union with an
# array in one constructor), in the Lean reconstruction through the sat.smt
# clause log. Arrays (QF_AX, QF_AUFLIA) and datatypes with fields, and
# arrays of datatypes (round 11), are certified; a datatype with an array
# field is rejected by the frontend ("unsupported sort: Array(Int, Int)
# (field cells of datatype Mem; fields of datatypes are Int, Real, Bool,
# uninterpreted sorts, and datatypes)"), and an accessor into an array
# sort, read with select, by the replay ("unsupported array operator:
# cells"), although Z3 refutes these inputs at once with the datatype,
# array, euf, and farkas hints the pipeline reads. Recursion through an
# array field stays rejected (test_proof_to_lean_recursive.py). Validation
# without Lean, and end-to-end checks that need the z3 executable and the
# pinned Lean toolchain.
############################################
from pathlib import Path
import sys
import unittest
import warnings

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import lean_test_support
from test_proof_to_lean_datatype import _check_in_lean
from test_proof_to_lean_lia import _hints, _z3_available

_MEM = "(declare-datatypes ((Mem 0)) (((mem (cells (Array Int Int)) (size Int)))))\n"

# Documented inputs, all unsat (z3 answers at once).
ARRAY_FIELD_INPUTS = {
    # A read of the field next to the record's Int field.
    "field_read_against_size": _MEM + "(declare-const m Mem)\n(assert (= (select (cells m) 0) (size m)))\n"
                                      "(assert (< (select (cells m) 0) (size m)))\n(check-sat)\n",
    # The accessor reads back the constructor's array.
    "constructor_keeps_its_array": _MEM + "(declare-const a (Array Int Int))\n(declare-const m Mem)\n"
                                          "(assert (= m (mem a 3)))\n"
                                          "(assert (not (= (select (cells m) 0) (select a 0))))\n(check-sat)\n",
    # Congruence through the accessor and the read.
    "equal_records_have_equal_arrays": _MEM + "(declare-const m1 Mem)\n(declare-const m2 Mem)\n(declare-const i Int)\n"
                                              "(assert (= m1 m2))\n"
                                              "(assert (not (= (select (cells m1) i) (select (cells m2) i))))\n"
                                              "(check-sat)\n",
    # A store into the field, rebuilt into a record (array lemmas).
    "store_through_a_record": _MEM + "(declare-const m1 Mem)\n(declare-const m2 Mem)\n"
                                     "(assert (= m2 (mem (store (cells m1) 0 5) (size m1))))\n"
                                     "(assert (not (= (select (cells m2) 0) 5)))\n(check-sat)\n",
    # Eta with an array field: records with equal fields are equal.
    "records_with_equal_fields_are_equal": _MEM + "(declare-const m1 Mem)\n(declare-const m2 Mem)\n"
                                                  "(assert (= (cells m1) (cells m2)))\n"
                                                  "(assert (= (size m1) (size m2)))\n"
                                                  "(assert (not (= m1 m2)))\n(check-sat)\n",
    # A program state whose heap is updated (a field update of an array).
    "heap_update": "(declare-datatypes ((State 0)) (((state (heap (Array Int Int)) (pc Int)))))\n"
                   "(declare-const s State)\n(declare-const t State)\n"
                   "(assert (= t ((_ update-field heap) s (store (heap s) (pc s) 7))))\n"
                   "(assert (not (= (select (heap t) (pc s)) 7)))\n(check-sat)\n",
    # An array in one constructor of a tagged union.
    "array_in_one_constructor": "(declare-datatypes ((Val 0)) (((num (n Int)) (vec (elems (Array Int Int))))))\n"
                                "(declare-const v Val)\n(declare-const a (Array Int Int))\n"
                                "(assert (= v (vec a)))\n(assert ((_ is num) v))\n(check-sat)\n",
    # A Bool-valued array field and a constant array argument.
    "bool_array_field": "(declare-datatypes ((Bag 0)) (((bag (members (Array Int Bool)) (card Int)))))\n"
                        "(declare-const s Bag)\n(assert (select (members s) 1))\n"
                        "(assert (= s (bag ((as const (Array Int Bool)) false) 0)))\n(check-sat)\n",
    # An array into an uninterpreted sort (qf_uf), indexed by Bool: an
    # array field indexed by an uninterpreted sort is rejected
    # (test_arrays_indexed_by_an_uninterpreted_sort_stay_rejected).
    "array_into_a_sort": "(declare-sort U 0)\n(declare-datatypes ((G 0)) (((g (succ (Array Bool U)) (root U)))))\n"
                         "(declare-const x G)\n(declare-const a (Array Bool U))\n(declare-const r U)\n"
                         "(assert (= x (g a r)))\n"
                         "(assert (not (= (select (succ x) (= r (root x))) (select a true))))\n(check-sat)\n",
}

FRAGMENTS = {
    "field_read_against_size": "qf_uflia",
    "array_into_a_sort": "qf_uf",
}

# An array field indexed by an uninterpreted sort, which the generator's
# first version of this file had as a documented input ((Array U U), qf_uf).
# Lean's constructor takes the array injected into the carrier _m.U and the
# accessor reads it back (dt_select), so the injection of U -> U into U is
# one-to-one, which leaves _m.U a single value (Cantor): every hypothesis
# that two values of U differ would be refutable, the input satisfiable or
# not. So it is rejected, by the frontend and by the reconstructor.
_SORT_INDEXED = ("(declare-sort U 0)\n(declare-datatypes ((G 0)) (((g (succ (Array U U)) (root U)))))\n"
                 "(declare-const x G)\n(assert (= (select (succ x) (root x)) (root x)))\n"
                 "(assert (not (= (select (succ x) (root x)) (root x))))\n(check-sat)\n")


def _export(source):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", "native proof trimming|replaying the untrimmed log", RuntimeWarning)
        return proof_certificate.export_clause_log_certificate(source)


class TestArrayFieldExport(unittest.TestCase):
    """The frontend and its classification, without Lean."""

    def test_datatypes_with_array_fields_are_sorts_of_the_uf_fragments(self):
        for name, fragment in FRAGMENTS.items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(ARRAY_FIELD_INPUTS[name], z3.Context(), integer=True)
                self.assertEqual(found, fragment)

    def test_every_documented_input_is_accepted_by_the_frontend(self):
        for name, source in ARRAY_FIELD_INPUTS.items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
                self.assertIn(found, ("qf_uf", "qf_uflia", "qf_uflra", "qf_uflira"))

    def test_recursion_through_an_array_field_stays_rejected(self):
        # Acyclicity through an array's reads is not stated.
        source = ("(declare-datatypes ((T 0)) (((leaf) (node (kids (Array Int T))))))\n(declare-const t T)\n"
                  "(assert (= t (node ((as const (Array Int T)) t))))\n(check-sat)\n")
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "unsupported sort|recursive"):
            proof_certificate.parse_assertions(source, z3.Context(), integer=True)

    def test_arrays_indexed_by_an_uninterpreted_sort_stay_rejected(self):
        # Also through a nested array: a row indexed by U, an index that is an array into U.
        nested = ("(declare-sort U 0)\n(declare-datatypes ((G 0)) (((g (succ %s) (root U)))))\n"
                  "(declare-const x G)\n(declare-const y G)\n(assert (not (= x y)))\n(check-sat)\n")
        for source in (_SORT_INDEXED, nested % "(Array Int (Array U Int))", nested % "(Array (Array Int U) Int)"):
            with self.subTest(source=source.split("\n")[1]):
                with self.assertRaisesRegex(proof_certificate.ProofExportError,
                                            "an array field is not indexed by an uninterpreted sort"):
                    proof_certificate.parse_assertions(source, z3.Context(), integer=True)

    def test_the_legacy_core_rejects_them_explicitly(self):
        with self.assertRaisesRegex(proof_certificate.ProofExportError, "through the clause log only"):
            proof_certificate.export_certificate(ARRAY_FIELD_INPUTS["constructor_keeps_its_array"])


class TestArrayFieldValidation(unittest.TestCase):
    """The certificates, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_fields_rest_on_datatype_and_array_lemmas(self):
        certificate = _export(ARRAY_FIELD_INPUTS["store_through_a_record"])
        self.assertTrue({"datatype", "array"} <= _hints(certificate), _hints(certificate))
        certificate = _export(ARRAY_FIELD_INPUTS["records_with_equal_fields_are_equal"])
        self.assertIn("datatype", _hints(certificate))


class TestArrayFieldLeanIntegration(unittest.TestCase):
    """End-to-end through the clause log: certificate, Lean reconstruction, kernel check."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_documented_inputs_verify(self):
        certificates = {}
        for name, source in ARRAY_FIELD_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = _export(source)
        lean_test_support.prefetch((ARRAY_FIELD_INPUTS[name], certificate)
                                   for name, certificate in certificates.items())
        for name, certificate in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, ARRAY_FIELD_INPUTS[name], certificate=certificate)
        self.assertEqual(set(certificates), set(ARRAY_FIELD_INPUTS))


if __name__ == "__main__":
    unittest.main()
