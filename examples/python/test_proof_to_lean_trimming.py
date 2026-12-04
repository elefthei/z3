############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Tests for Z3's proof trimmer (solver.proof.trim) on the clause logs of
# nonlinear and parametric-datatype inputs. The exporter trims every log
# above 4 KB before replaying it (proof_clause_log.trim_clause_log); when
# the trimmer fails, or its output lacks what the replay needs, the exporter
# warns and replays the whole untrimmed log, which certifies the same input
# more slowly. Three trimmer defects make that fallback the rule on these
# inputs rather than the exception:
#   - an empty clause Z3 infers with a theory hint (nla, arith) whose clause
#     lost the literals false at the base level: "proof trimming: the empty
#     clause is a theory axiom whose premises are unknown"
#     (src/sat/sat_proof_trim.cpp), although the hint's literals name them;
#   - the trimmed log keeps a clause nlsat assumed but drops its
#     nlsat-assumed hint and the "; assumed" comment that ties the two, so
#     the replay cannot use the hint's facts (round 13): "the trimmed log
#     drops the nlsat-assumed hints of its assumed clauses";
#   - a log over Z3's predeclared (List T) declares List again, and the
#     trimmer's parser rejects it: "sort already defined List".
# z3test's regressions/smt2/nl37.smt2 (queries 2, 5) and z3.16.smt2 (query
# 1) are such inputs. Validation without Lean, and end-to-end checks that
# need the z3 executable and the pinned Lean toolchain.
############################################
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import warnings

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_clause_log
import lean_test_support
from test_proof_to_lean_datatype import _check_in_lean
from test_proof_to_lean_lia import _z3_available
from test_proof_to_lean_nla_implied import IMPLIED_INPUTS
from test_proof_to_lean_nla_powers import POWER_INPUTS, POWER_REGRESSIONS
from test_proof_to_lean_nla_records import SBV_INPUTS
from test_proof_to_lean_nlsat_assumed import ASSUMED_INPUTS

# z3test regressions/smt2/z3.16.smt2, verbatim (MIT license, Copyright (c)
# Microsoft Corporation); query 1 is unsat.
Z3TEST_Z3_16 = """
; Copyright (c) 2015 Microsoft Corporation
(set-option :auto-config true)
(set-option :produce-models true)

(declare-const l1 (List Int))
(declare-const l2 (List Int))
(declare-const l3 (List Int))
(declare-const x Int)
(assert (not (= l1 nil)))
(assert (not (= l2 nil)))
(assert (= (head l1) (head l2)))
(assert (not (= l1 l2)))
(assert (= l3 (insert x l2)))
(assert (> x 100))
(check-sat)
;(get-model)
(assert (= (tail l1) (tail l2)))
(check-sat)
"""

# (source, query) of inputs whose logs the trimmer rejects today, by defect.
EMPTY_THEORY_CLAUSE = {
    "sbv_sum_of_halves_and_thirds": (SBV_INPUTS["sum_of_halves_and_thirds"], None),
    "square_one_selects_a_branch": IMPLIED_INPUTS["square_one_selects_a_branch"],
    "z3test_nl37_q2": ASSUMED_INPUTS["z3test_nl37_q2"],
    "fourth_power_is_two": (POWER_REGRESSIONS["fourth_power_is_two"], None),
}
DROPPED_ASSUMED_HINTS = {
    "square_nine_through_a_function": ASSUMED_INPUTS["square_nine_through_a_function"],
    "fifth_power_is_two": (POWER_INPUTS["fifth_power_is_two"], None),
}
PREDECLARED_LIST = {
    "z3test_z3_16_q1": (Z3TEST_Z3_16, 1),
}
TRIM_INPUTS = dict(EMPTY_THEORY_CLAUSE, **DROPPED_ASSUMED_HINTS, **PREDECLARED_LIST)


def _log(source, query):
    commands, _, _ = proof_certificate.query_snapshot(source, query)
    return proof_clause_log.run_clause_log(proof_certificate.default_z3_executable(), commands)


def _export_without_fallback(test, source, query):
    """Export through the clause log with every RuntimeWarning an error: the trimmed log is replayed."""
    with warnings.catch_warnings():
        warnings.simplefilter("error", RuntimeWarning)
        try:
            return proof_certificate.export_clause_log_certificate(source, query=query)
        except RuntimeWarning as warning:
            test.fail("the exporter fell back to the untrimmed log: %s" % str(warning)[:400])


class TestTrimmer(unittest.TestCase):
    """Z3's trimmer and the exporter's use of it, without Lean."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_the_logs_are_large_enough_to_trim(self):
        # The premise: each log is above the exporter's threshold, so it is
        # handed to the trimmer.
        for name, (source, query) in TRIM_INPUTS.items():
            with self.subTest(name=name):
                self.assertGreaterEqual(len(_log(source, query)), proof_clause_log._TRIM_THRESHOLD)

    def test_the_trimmer_accepts_the_logs(self):
        for name, (source, query) in TRIM_INPUTS.items():
            with self.subTest(name=name):
                log = _log(source, query)
                with tempfile.TemporaryDirectory() as directory:
                    path = Path(directory) / "proof.smt2"
                    path.write_text(log)
                    run = subprocess.run([proof_certificate.default_z3_executable(), "-smt2",
                                          "solver.proof.trim=true", str(path)], capture_output=True, text=True)
                self.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[-1500:])
                self.assertNotIn("(error", run.stdout, run.stdout[-1500:])

    def test_trimmed_logs_keep_the_hints_of_assumed_clauses(self):
        # A clause nlsat assumed keeps its nlsat-assumed hint in the trimmed
        # log, so the replay of the trimmed log can use the hint's facts.
        for name, (source, query) in DROPPED_ASSUMED_HINTS.items():
            with self.subTest(name=name):
                log = _log(source, query)
                self.assertIn("nlsat-assumed", log)
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", RuntimeWarning)
                    trimmed = proof_clause_log.trim_clause_log(proof_certificate.default_z3_executable(), log)
                self.assertIsInstance(trimmed, proof_clause_log.TrimmedLog)
                self.assertIn("nlsat-assumed", trimmed)

    def test_the_exporter_replays_the_trimmed_logs(self):
        for name, (source, query) in TRIM_INPUTS.items():
            with self.subTest(name=name):
                _export_without_fallback(self, source, query)


class TestTrimmedLeanIntegration(unittest.TestCase):
    """End-to-end: the certificates of the trimmed logs, reconstructed and kernel-checked."""

    @classmethod
    def setUpClass(cls):
        if not _z3_available():
            raise unittest.SkipTest("the z3 executable is required for the clause log")

    def test_trimmed_certificates_verify(self):
        certificates = {}
        for name, (source, query) in TRIM_INPUTS.items():
            with self.subTest(name=name, stage="export"):
                certificates[name] = (source, _export_without_fallback(self, source, query))
        certificates = {name: pair for name, pair in certificates.items() if pair[1] is not None}
        lean_test_support.prefetch(certificates.values())
        for name, (source, certificate) in certificates.items():
            with self.subTest(name=name, stage="lean"):
                _check_in_lean(self, source, certificate=certificate)
        self.assertEqual(set(certificates), set(TRIM_INPUTS))


if __name__ == "__main__":
    unittest.main()
