############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for datatypes with fields (declare-datatype(s) whose constructors
# take arguments: records, tagged unions, and finite products of
# enumerations) in the Lean reconstruction, certified through the sat.smt
# clause log. Enumerations (nullary constructors only) are certified since
# 2026-11-06 (test_proof_to_lean_enum.py); every other datatype is still
# rejected by the frontend ("only enumeration datatypes"), although Z3 solves
# these inputs instantly and its clause log justifies every step with the
# datatype solver's `datatype` hints next to euf, farkas and tseitin ones.
# The fragment pinned here is non-recursive and non-parametric datatypes
# whose fields are of sorts the UF fragments already support (Int, Real,
# Bool, uninterpreted sorts, enumerations, and other such datatypes);
# recursive ones are tested in test_proof_to_lean_recursive.py, parametric
# ones in test_proof_to_lean_parametric.py. Validation
# without Lean, and end-to-end checks that need the z3 executable and the
# pinned Lean toolchain.
############################################
import copy
import json
from pathlib import Path
import re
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
from test_proof_to_lean_lia import _STANDARD_AXIOMS, _hints, _z3_available

_PAIR = "(declare-datatypes ((Pair 0)) (((mk (fst Int) (snd Int)))))\n"
_SHAPE = "(declare-datatypes ((Shape 0)) (((circle (radius Int)) (square (side Int)) (empty))))\n"
_COLOR = "(declare-datatypes ((Color 0)) (((red) (green) (blue))))\n"

# Documented inputs, all unsat. Each refutation needs what a datatype with
# fields is: its accessors read back a constructor's arguments, its
# constructors are injective and pairwise distinct, and every value is one
# constructor applied to its fields.
DATATYPE_INPUTS = {
    # Equal records have equal fields (congruence through an accessor; the
    # clause log adds the datatype solver's p = (mk (fst p) (snd p))).
    "equal_records_have_equal_fields": _PAIR + """(declare-const p Pair)
(declare-const q Pair)
(assert (= p q))
(assert (not (= (fst p) (fst q))))
(check-sat)
""",
    # Records with equal fields are equal (a single constructor: every value
    # is the constructor applied to its fields), over an uninterpreted sort.
    "records_with_equal_fields_are_equal": """(declare-sort U 0)
(declare-datatypes ((Box 0)) (((box (left U) (right U)))))
(declare-const p Box)
(declare-const q Box)
(assert (= (left p) (left q)))
(assert (= (right p) (right q)))
(assert (not (= p q)))
(check-sat)
""",
    # Injectivity of a constructor, which Z3's rewriter applies before the
    # search: the clause log assumes (= a c) for the input's
    # (= (mk a b) (mk c b)), so the certificate must link the two.
    "constructor_is_injective": _PAIR + """(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(assert (= (mk a b) (mk c b)))
(assert (not (= a c)))
(check-sat)
""",
    # Two constructors with fields never build the same value.
    "constructors_differ": _SHAPE + """(declare-const x Shape)
(declare-const r Int)
(declare-const s Int)
(assert (= x (circle r)))
(assert (= x (square s)))
(check-sat)
""",
    # Every value is built by one of the constructors (recognizers, and a
    # nullary constructor next to ones with fields).
    "every_value_has_a_constructor": _SHAPE + """(declare-const x Shape)
(assert (not ((_ is circle) x)))
(assert (not ((_ is square) x)))
(assert (not (= x empty)))
(check-sat)
""",
    # A recognized value is its constructor applied to its accessor.
    "recognizer_and_accessor": _SHAPE + """(declare-const x Shape)
(assert ((_ is circle) x))
(assert (= (radius x) 2))
(assert (not (= x (circle 2))))
(check-sat)
""",
    # A field of an enumeration sort.
    "enumeration_field": _COLOR + """(declare-datatypes ((Pixel 0)) (((pixel (color Color) (bright Int)))))
(declare-const p Pixel)
(declare-const k Int)
(assert (= p (pixel green k)))
(assert (or (= (color p) red) (= (color p) blue)))
(check-sat)
""",
    # Linear arithmetic over the fields of a record (the shape of the
    # rationals SBV declares, z3test regressions/smt2/10220.smt2, without its
    # products).
    "linear_rational_record": """(declare-datatype Rat ((rat (num Int) (den Int))))
(declare-const s Rat)
(declare-const x Int)
(assert (< 0 (den s)))
(assert (= s (rat 3 x)))
(assert (< x 1))
(check-sat)
""",
    # Real fields and a Farkas combination through accessors.
    "real_fields": """(declare-datatype Point ((point (px Real) (py Real))))
(declare-const u Point)
(declare-const v Point)
(assert (= v (point (+ (px u) 1.0) (py u))))
(assert (<= (px v) (px u)))
(check-sat)
""",
    # A Bool field next to an Int field.
    "bool_and_int_fields": """(declare-datatype Flags ((flags (ready Bool) (count Int))))
(declare-const s Flags)
(declare-const t Flags)
(assert (ready s))
(assert (= t (flags (not (ready s)) (+ (count s) 1))))
(assert (or (ready t) (< (count t) (count s))))
(check-sat)
""",
    # A function into a record sort.
    "function_into_records": """(declare-sort U 0)
(declare-datatypes ((Pair 0)) (((mk (fst Int) (snd Int)))))
(declare-fun f (U) Pair)
(declare-const a U)
(declare-const b U)
(assert (= a b))
(assert (= (fst (f a)) 1))
(assert (= (fst (f b)) 2))
(check-sat)
""",
    # An ite over records, read through accessors.
    "record_ite": _PAIR + """(declare-const c Bool)
(declare-const p Pair)
(assert (= p (ite c (mk 1 2) (mk 3 4))))
(assert (> (fst p) (snd p)))
(check-sat)
""",
    # A record of two enumeration fields has four values, so five pairwise
    # distinct records do not exist (case splits over the fields).
    "finite_record_pigeonhole": """(declare-datatype Bit ((zero) (one)))
(declare-datatype Two ((two (hi Bit) (lo Bit))))
(declare-const a Two)
(declare-const b Two)
(declare-const c Two)
(declare-const d Two)
(declare-const e Two)
(assert (distinct a b c d e))
(check-sat)
""",
    # A datatype nested in another and used directly, with recognizers in
    # the clause log (iter-008 review: a replay that registered Shape's
    # recognizers once as a leaf and again through W's closure rejected
    # these with "ill-sorted recognizer application in the clause log").
    "nested_and_direct_with_recognizers": """(declare-sort S 0)
(declare-datatypes ((Shape 0)) (((circle (radius Int)) (square (side Int) (tag S)) (empty))))
(declare-datatypes ((W 0)) (((w (sh Shape) (b Bool)))))
(declare-const x Shape)
(declare-const y W)
(assert (= (sh y) x))
(assert (not ((_ is circle) x)))
(assert (not ((_ is square) x)))
(assert (not (= x empty)))
(check-sat)
""",
    "nested_and_direct_one_recognizer": """(declare-datatypes ((Shape 0)) (((circle (radius Int)) (empty))))
(declare-datatypes ((W 0)) (((w (sh Shape)))))
(declare-const x Shape)
(declare-const y W)
(assert (= (sh y) x))
(assert (not ((_ is circle) x)))
(assert (not (= x empty)))
(check-sat)
""",
}

# The fragment of each input whose terms settle it: datatypes with fields
# are sorts of the UF fragments, as enumerations are, and their Int and
# Real fields bring the arithmetic of the fields' sorts.
FRAGMENTS = {
    "records_with_equal_fields_are_equal": "qf_uf",
    "finite_record_pigeonhole": "qf_uf",
    "equal_records_have_equal_fields": "qf_uflia",
    "constructors_differ": "qf_uflia",
    "linear_rational_record": "qf_uflia",
    "enumeration_field": "qf_uflia",
    "real_fields": "qf_uflra",
}

# Moved here from test_proof_to_lean_enum.py's test_other_datatypes_are_rejected,
# where they were rejected: a recognizer of a record over Int, and a record
# with an enumeration field. Both are now part of the fragment.
FORMERLY_REJECTED = {
    "pair_recognizer": "(declare-datatypes ((P 0)) (((pair (fst Int) (snd Int)))))\n(declare-const x P)\n"
                       "(assert (not ((_ is pair) x)))\n(check-sat)\n",
    "enumeration_record": _COLOR + "(declare-datatypes ((P 0)) (((mk (fst Color)))))\n(declare-const p P)\n"
                          "(assert (= (fst p) red))\n(assert (= (fst p) green))\n(check-sat)\n",
}

# Still outside the fragment, each with the reason named.
STILL_REJECTED = {
    # Recursive datatypes (a list, and mutually recursive trees and forests)
    # moved to test_proof_to_lean_recursive.py's FORMERLY_REJECTED.
    # Parametric datatypes moved to test_proof_to_lean_parametric.py's
    # FORMERLY_REJECTED (parametric_record).
    # A field of a sort no fragment supports.
    "(declare-datatype B ((b (bits (_ BitVec 4)))))\n(declare-const x B)\n"
    "(assert (= (bits x) #x1))": "unsupported sort",
}


def _statement(text):
    return text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]


class TestDatatypeExport(unittest.TestCase):
    """The frontend and its classification, without Lean."""

    def test_datatypes_with_fields_are_sorts_of_the_uf_fragments(self):
        for name, fragment in FRAGMENTS.items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(DATATYPE_INPUTS[name], z3.Context(), integer=True)
                self.assertEqual(found, fragment)

    def test_every_documented_input_is_accepted_by_the_frontend(self):
        for name, source in dict(DATATYPE_INPUTS, **FORMERLY_REJECTED).items():
            with self.subTest(name=name):
                _, found = proof_certificate.parse_assertions(source, z3.Context(), integer=True)
                self.assertIn(found, ("qf_uf", "qf_uflia", "qf_uflra", "qf_uflira"))

    def test_unsupported_field_datatypes_stay_rejected(self):
        for source, message in STILL_REJECTED.items():
            with self.subTest(source=source):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, message):
                    proof_certificate.parse_assertions(source + "\n(check-sat)\n", z3.Context(), integer=True)

    def test_the_legacy_core_rejects_datatypes_with_fields_explicitly(self):
        # As for enumerations: the legacy proof object's datatype steps are
        # not encoded, so only the clause log certifies these inputs.
        for name in ("constructors_differ", "records_with_equal_fields_are_equal"):
            with self.subTest(name=name):
                with self.assertRaisesRegex(proof_certificate.ProofExportError, "through the clause log only"):
                    proof_certificate.export_certificate(DATATYPE_INPUTS[name])


class TestDatatypeValidation(unittest.TestCase):
    """The reconstructor's checks of the certificate against the input, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_nested_datatypes_used_directly_export(self):
        # Each datatype's recognizers are known once, whichever way the
        # replay reaches it (as a leaf, through another's fields, or both).
        for name in ("nested_and_direct_with_recognizers", "nested_and_direct_one_recognizer"):
            with self.subTest(name=name):
                certificate = proof_certificate.export_clause_log_certificate(DATATYPE_INPUTS[name])
                self.assertIn("datatype", _hints(certificate))

    def test_clause_log_certificates_carry_datatype_hints(self):
        # The refutations rest on the datatype solver: its hints are kept,
        # not dropped or turned into trusted steps.
        for name in ("constructors_differ", "every_value_has_a_constructor", "records_with_equal_fields_are_equal"):
            with self.subTest(name=name):
                certificate = proof_certificate.export_clause_log_certificate(DATATYPE_INPUTS[name])
                self.assertIn("datatype", _hints(certificate))

    def test_constructor_signatures_are_checked_against_the_input(self):
        # A constructor whose fields change sort is not the input's.
        source = DATATYPE_INPUTS["constructors_differ"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        constructors = [d for d in certificate["declarations"]
                        if d["kind"] == z3.Z3_OP_DT_CONSTRUCTOR and d["name"] == "circle"]
        self.assertTrue(constructors)
        tampered = copy.deepcopy(certificate)
        for declaration in tampered["declarations"]:
            if declaration["kind"] == z3.Z3_OP_DT_CONSTRUCTOR and declaration["name"] == "circle":
                declaration["domain"] = ["Real"]
        with self.assertRaises(proof_to_lean.ReconstructionError):
            proof_to_lean.reconstruct(source, tampered)

    def test_accessors_are_checked_against_the_input(self):
        # Reading the other field of the record changes an assertion.
        source = DATATYPE_INPUTS["equal_records_have_equal_fields"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        accessors = [d for d in certificate["declarations"] if d["kind"] == z3.Z3_OP_DT_ACCESSOR]
        self.assertIn("fst", {d["name"] for d in accessors})
        tampered = copy.deepcopy(certificate)
        for declaration in tampered["declarations"]:
            if declaration["kind"] == z3.Z3_OP_DT_ACCESSOR and declaration["name"] == "fst":
                declaration["name"] = "nosuchfield"
        with self.assertRaises(proof_to_lean.ReconstructionError):
            proof_to_lean.reconstruct(source, tampered)


def _check_in_lean(test, source, certificate=None):
    """Export through the clause log, reconstruct, and kernel-check once; return the certificate."""
    if certificate is None:
        certificate = proof_certificate.export_clause_log_certificate(source)
    text, report = lean_test_support.check(test, source, certificate)
    test.assertEqual(_statement(text).count("    (_h"), len(certificate["assertions"]))
    test.assertNotIn("sorry", text)
    test.assertTrue(_STANDARD_AXIOMS in report or "does not depend on any axioms" in report, report)
    return certificate


class TestDatatypeLeanIntegration(unittest.TestCase):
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
        return certificates, hints

    def test_documented_inputs_verify(self):
        certificates, hints = self._verify_all(DATATYPE_INPUTS)
        self.assertEqual(set(certificates), set(DATATYPE_INPUTS))
        self.assertIn("datatype", hints)

    def test_formerly_rejected_inputs_verify(self):
        certificates, _ = self._verify_all(FORMERLY_REJECTED)
        self.assertEqual(set(certificates), set(FORMERLY_REJECTED))

    def test_cli_publishes_a_checked_record_proof(self):
        # The documented command line: proof_certificate.py picks the clause
        # log for a datatype input and proof_to_lean.py publishes the file
        # only after Lean accepted it.
        import subprocess
        import tempfile
        source = DATATYPE_INPUTS["linear_rational_record"]
        with tempfile.TemporaryDirectory() as directory:
            smt2 = Path(directory) / "rational.smt2"
            smt2.write_text(source)
            exported = subprocess.run([sys.executable, str(_EXAMPLES / "proof_certificate.py"), str(smt2)],
                                      capture_output=True, text=True)
            self.assertEqual(exported.returncode, 0, exported.stderr)
            bundle = Path(directory) / "rational.json"
            bundle.write_text(exported.stdout)
            lean = Path(directory) / "rational.lean"
            checked = subprocess.run([sys.executable, str(_EXAMPLES / "proof_to_lean.py"), str(smt2), str(bundle),
                                      "-o", str(lean)], capture_output=True, text=True)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertTrue(lean.exists())


# A satisfiable input (z3: a = 2, b = 3, p = (mk 2 3)): no certificate of it
# may ever be published. Round 1's reconstruction (dropped, iter-001 review)
# turned only the last declaration of a constructor into a Lean function and
# printed the nodes of an earlier copy as the bare constant `_m.ctors k`,
# dropping their arguments, so the certificate below checked in Lean.
SATISFIABLE_PAIRS = _PAIR + """(declare-const a Int)
(declare-const b Int)
(declare-const p Pair)
(assert (= p (mk a b)))
(assert (not (= p (mk b a))))
(assert (not (= a b)))
(check-sat)
"""

# A satisfiable input whose certificate declares the accessor twice: the
# reconstruction crashed with KeyError on the second copy's kind.
SATISFIABLE_FIELDS = _PAIR + """(declare-const p Pair)
(declare-const q Pair)
(assert (not (= (fst p) (fst q))))
(check-sat)
"""


def _declaration(kind, name, domain, sort, parameters=()):
    return {"kind": kind, "name": name, "domain": list(domain), "range": sort, "parameters": list(parameters)}


def _node(declaration, arguments=()):
    return {"declaration": declaration, "arguments": list(arguments)}


def _metadata():
    """The header of a genuine clause-log certificate (format, versions, query) to tamper with."""
    certificate = proof_certificate.export_clause_log_certificate(
        "(declare-const x Int)\n(assert (> x 0))\n(assert (< x 0))\n(check-sat)\n")
    return {key: value for key, value in certificate.items()
            if key not in ("declarations", "nodes", "assertions", "proof", "rule_counts", "source_smt2")}


def duplicated_constructor_certificate():
    """A certificate of SATISFIABLE_PAIRS that declares mk twice: the first copy builds both (mk a b) and
    (mk b a); the second only an unreferenced node. One false euf lemma, (or (not (= p (mk a b))) (= p (mk b
    a)) (= a b)), and a unit resolution against the three assertions refute the input."""
    U, D = z3.Z3_OP_UNINTERPRETED, _declaration
    declarations = [
        D(U, "p", [], "Pair"), D(U, "a", [], "Int"), D(U, "b", [], "Int"),
        D(z3.Z3_OP_EQ, "=", ["Int", "Int"], "Bool"),
        D(z3.Z3_OP_DT_CONSTRUCTOR, "mk", ["Int", "Int"], "Pair"),  # 4: the copy the proof uses
        D(z3.Z3_OP_EQ, "=", ["Pair", "Pair"], "Bool"),
        D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool"),
        D(z3.Z3_OP_PR_ASSERTED, "asserted", ["Bool"], "Proof"),
        D(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], "Proof", ["euf"]),
        D(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool"),  # as the exporter declares every or
        D(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", ["Proof", "Proof", "Proof", "Proof", "Bool"], "Proof"),
        D(z3.Z3_OP_FALSE, "false", [], "Bool"),
        D(z3.Z3_OP_DT_CONSTRUCTOR, "mk", ["Int", "Int"], "Pair"),  # 12: a second copy
    ]
    N = _node
    nodes = [N(0), N(1), N(2), N(3, [1, 2]),  # 0 p, 1 a, 2 b, 3 (= a b)
             N(4, [1, 2]), N(4, [2, 1]),  # 4 (mk a b), 5 (mk b a)
             N(5, [0, 4]), N(5, [0, 5]),  # 6 (= p (mk a b)), 7 (= p (mk b a))
             N(6, [7]), N(6, [6]),  # 8 (not 7), 9 (not 6)
             N(9, [9, 7, 3]), N(8, [10]),  # 10 the clause, 11 its euf lemma
             N(7, [6]), N(7, [8]),  # 12, 13 asserted
             N(11), N(6, [3]), N(7, [15]),  # 14 false, 15 (not (= a b)), 16 asserted
             N(10, [11, 12, 13, 16, 14]),  # 17 the refutation
             N(12, [1, 2])]  # 18 (mk a b) through the second copy, unreferenced
    return dict(_metadata(), fragment="qf_uflia", declarations=declarations, nodes=nodes, assertions=[6, 8, 15],
                proof=17, source_smt2=SATISFIABLE_PAIRS,
                rule_counts={"asserted": 3, "th-lemma": 1, "unit-resolution": 1})


def duplicated_accessor_certificate():
    """A certificate of SATISFIABLE_FIELDS that declares fst twice (the second copy names an unreferenced
    node) and refutes the input by a false euf lemma, (= (fst p) (fst q))."""
    U, D, N = z3.Z3_OP_UNINTERPRETED, _declaration, _node
    declarations = [
        D(U, "p", [], "Pair"), D(U, "q", [], "Pair"),
        D(z3.Z3_OP_DT_ACCESSOR, "fst", ["Pair"], "Int"),
        D(z3.Z3_OP_EQ, "=", ["Int", "Int"], "Bool"), D(z3.Z3_OP_NOT, "not", ["Bool"], "Bool"),
        D(z3.Z3_OP_PR_ASSERTED, "asserted", ["Bool"], "Proof"),
        D(z3.Z3_OP_PR_TH_LEMMA, "th-lemma", ["Bool"], "Proof", ["euf"]),
        D(z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", ["Proof", "Proof", "Bool"], "Proof"),
        D(z3.Z3_OP_FALSE, "false", [], "Bool"),
        D(z3.Z3_OP_DT_ACCESSOR, "fst", ["Pair"], "Int"),  # 9: a second copy
    ]
    nodes = [N(0), N(1), N(2, [0]), N(2, [1]), N(3, [2, 3]), N(4, [4]), N(6, [4]), N(5, [5]), N(8),
             N(7, [6, 7, 8]), N(9, [0])]
    return dict(_metadata(), fragment="qf_uflia", declarations=declarations, nodes=nodes, assertions=[5], proof=9,
                source_smt2=SATISFIABLE_FIELDS, rule_counts={"asserted": 1, "th-lemma": 1, "unit-resolution": 1})


class TestDatatypeTampering(unittest.TestCase):
    """Certificates that misuse constructor and accessor declarations are never published (iter-001 review:
    a duplicated constructor declaration let Lean accept a refutation of a satisfiable input)."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def _assert_satisfiable(self, source):
        solver = z3.Solver()
        solver.from_string(source)
        self.assertEqual(solver.check(), z3.sat)

    def _assert_never_published(self, source, certificate):
        """Neither the reconstruction nor Lean accepts the certificate, and the reconstruction fails only
        with ReconstructionError (not a crash); the command line publishes nothing."""
        self._assert_satisfiable(source)
        try:
            text = proof_to_lean.reconstruct(source, copy.deepcopy(certificate))
        except proof_to_lean.ReconstructionError:
            text = None
        if text is not None:
            with tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / "tampered.lean"
                output.write_text(text)
                result = lean_test_support.run_check_lean(output)
            self.assertNotEqual(result.returncode, 0,
                                "Lean accepted a refutation of a satisfiable input:\n"
                                + "\n".join(line for line in text.split("\n") if "def term_" in line))
        with tempfile.TemporaryDirectory() as directory:
            smt2, bundle, lean = (Path(directory) / name for name in ("input.smt2", "input.json", "input.lean"))
            smt2.write_text(source)
            bundle.write_text(json.dumps(certificate))
            run = subprocess.run([sys.executable, str(_EXAMPLES / "proof_to_lean.py"), str(smt2), str(bundle),
                                  "-o", str(lean)], capture_output=True, text=True)
            self.assertNotEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertNotIn("Traceback", run.stderr)
            self.assertFalse(lean.exists())

    def test_a_duplicated_constructor_never_refutes_a_satisfiable_input(self):
        self._assert_never_published(SATISFIABLE_PAIRS, duplicated_constructor_certificate())

    def test_a_duplicated_constructor_is_rejected_before_lean(self):
        # Whichever copy the proof's nodes use, a constructor with fields is
        # a function of its arguments: the reconstruction either rejects the
        # second declaration or converts both, and never prints a node of a
        # constructor with fields as a constant. Here the false euf lemma
        # leaves nothing for Lean to accept, so the reconstruction must not
        # produce a text in which (mk a b) and (mk b a) are one term.
        certificate = duplicated_constructor_certificate()
        try:
            text = proof_to_lean.reconstruct(SATISFIABLE_PAIRS, certificate)
        except proof_to_lean.ReconstructionError:
            return
        terms = dict(re.findall(r"def (term_\d+) [^\n]*:= ([^\n]*)", text))
        self.assertNotEqual(terms.get("term_4"), terms.get("term_5"), text)

    def test_a_duplicated_accessor_is_an_explicit_rejection(self):
        certificate = duplicated_accessor_certificate()
        self._assert_satisfiable(SATISFIABLE_FIELDS)
        try:
            proof_to_lean.reconstruct(SATISFIABLE_FIELDS, copy.deepcopy(certificate))
        except proof_to_lean.ReconstructionError:
            pass
        self._assert_never_published(SATISFIABLE_FIELDS, certificate)

    def test_declaration_kinds_cannot_be_swapped(self):
        # A constructor or an accessor of the input declared as an
        # uninterpreted function, and a constant declared as a constructor.
        source = DATATYPE_INPUTS["constructors_differ"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        declarations = certificate["declarations"]
        swaps = []
        for index, declaration in enumerate(declarations):
            if declaration["kind"] in (z3.Z3_OP_DT_CONSTRUCTOR, z3.Z3_OP_DT_ACCESSOR):
                swaps.append((index, z3.Z3_OP_UNINTERPRETED))
            elif declaration["kind"] == z3.Z3_OP_UNINTERPRETED and declaration["name"] == "x":
                swaps.append((index, z3.Z3_OP_DT_CONSTRUCTOR))
        kinds = {declarations[index]["kind"] for index, _ in swaps}
        self.assertTrue({z3.Z3_OP_DT_CONSTRUCTOR, z3.Z3_OP_UNINTERPRETED} <= kinds, declarations)
        for index, kind in swaps:
            tampered = copy.deepcopy(certificate)
            tampered["declarations"][index]["kind"] = kind
            with self.subTest(declaration=declarations[index]["name"], kind=kind):
                with self.assertRaises(proof_to_lean.ReconstructionError):
                    proof_to_lean.reconstruct(source, tampered)

    def test_an_accessor_cannot_read_another_constructor_field_sort(self):
        # The accessor's result sort is the input's field sort.
        source = DATATYPE_INPUTS["real_fields"]
        certificate = proof_certificate.export_clause_log_certificate(source)
        accessors = [index for index, declaration in enumerate(certificate["declarations"])
                     if declaration["kind"] == z3.Z3_OP_DT_ACCESSOR]
        self.assertTrue(accessors)
        for index in accessors:
            tampered = copy.deepcopy(certificate)
            tampered["declarations"][index]["range"] = "Int"
            with self.subTest(accessor=certificate["declarations"][index]["name"]):
                with self.assertRaises(proof_to_lean.ReconstructionError):
                    proof_to_lean.reconstruct(source, tampered)


if __name__ == "__main__":
    unittest.main()
