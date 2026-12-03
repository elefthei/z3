"""Offline observation fixtures. Pass --assets pointing to the verified read-only host tools."""

import argparse
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("observe", Path(__file__).with_name("discovery-observe.py"))
obs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(obs)

SOURCE = "a" * 40
STATS = "solve_ms=1.200 marshal_ms=0.100 check_ms=2.345 expressions=8 declarations=2 proof_nodes=5 semantics=legacy"
PARTIAL = ("diagnostic\tchecked\tpending=1\tfamilies=1\n"
           "obligation\trewrite\t1\t2\teq(Int -> Int)\nexpression\trewrite\t1\t2\t(x + 0 = x)\n"
           "readable\tquery=1\tverdict=PARTIAL 1\tpending=1\tfamilies=1\tshown=1\n"
           "readable\tfamily=1/1\trule=rewrite\tcount=1\tmembers=1\tnode=2\tnode-pending=1\n"
           "  node 2: premises: #0\n  premise #0: holds(true)\n"
           "  conclusion: equal((+ x#1:Int 0), x#1:Int)\n  source formula: holds((= (+ x#1:Int 0) x#1:Int))\n"
           "readable\tend\tquery=1\ndiagnose_ms=0.100\n")
ACCEPT = ("diagnostic\tchecked\tpending=0\tfamilies=0\n"
          "readable\tquery=2\tverdict=ACCEPT\tpending=0\tfamilies=0\tshown=0\nreadable\tend\tquery=2\ndiagnose_ms=0.010\n")
REJECT = ("diagnostic\trejected\tstage=proof-entry\tindex=2\tshape\n"
          "readable\tquery=1\tverdict=REJECT\tstage=proof-entry\tindex=2\n"
          "  node 2: rule=rewrite premises: #0\n  source formula: holds(false)\nreadable\tend\tquery=1\ndiagnose_ms=0.100\n")


def put(path, obj):
    path.write_text(json.dumps(obj) + "\n", encoding="utf8")


def jsonl(path, rows):
    path.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf8")


def session_out(verdict, pending):
    return (f"unsat\n; proof-check {verdict}\n; proof-stats {STATS} assertions=1 proof_edges=1 binder_nodes=0 "
            f"binder_edges=0 pending={pending}\n")


class Evidence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.report = self.tmp / "report"
        (self.report / "logs").mkdir(parents=True)
        self.checker = self.tmp / "green/checker/checker"
        self.checker.parent.mkdir(parents=True)
        self.checker.write_bytes(b"not executable; the normalizer never runs a supplied checker")
        put(self.checker.parent.parent / "build.json", dict(source_sha=SOURCE, checker_version="fixture",
            checker_sha256=obs.digest(self.checker), exit_code=0))
        self.frozen = self.tmp / "frozen.json"
        self.root = self.tmp / "inputs"
        self.root.mkdir()
        self.adapter, self.harness = obs.load_tools(assets)

    def select(self, names, cohort):
        self.names = names
        self.interactive = cohort == "fstar-build"
        cases = []
        for name in names:
            path = self.root / name
            path.write_text(f"; input {name}\n(check-sat)\n", encoding="utf8")
            cases.append(dict(path=name, sha256=obs.digest(path)))
        manifested = cohort == "qfff"
        manifest = self.root / "manifest.json"
        if manifested:
            put(manifest, dict(schema_version=1, source="fixture", seed="seed", generators=[dict(logic="QF_FF")],
                               per_logic=len(cases), cases=[dict(c, logic="QF_FF") for c in cases]))
            (self.report / "input-manifest.json").write_bytes(manifest.read_bytes())
        self.metadata = (self.harness.verify_manifest(self.root, ".", manifest, [self.root / n for n in names])
                         if manifested else {})
        put(self.frozen, dict(cases=cases, cohort=cohort, root=str(self.root), corpusPath=".", corpusCommit="b" * 40,
                              manifest=str(manifest) if manifested else None,
                              manifestSha256=obs.digest(manifest) if manifested else None))
        t, m = obs.LIMITS[cohort]
        put(self.report / "selection.json", dict(corpus_path=".", corpus_commit="b" * 40, z3_commit=SOURCE,
            checker_version="fixture", discovered=len(cases), paths=names, solver_timeout_ms=10000,
            case_timeout_seconds=60., total_timeout_seconds=float(t), memory_limit_mb=m,
            jobs=min(64, len(os.sched_getaffinity(0))), interactive=self.interactive,
            readable=self.interactive, **self.metadata))

    def row(self, i, name, stdout, stderr, code, outcome, replay=False):
        directory = "diagnostic-logs" if replay else "logs"
        (self.report / directory).mkdir(exist_ok=True)
        stem = f"{directory}/{i:06d}."
        r = dict(path=name, returncode=code, stdout=stem + "stdout", stderr=stem + "stderr", wall_seconds=.01,
                 outcome=outcome, verdict=outcome if self.interactive else stdout.strip()[:4096])
        (self.report / r["stdout"]).write_text(stdout)
        err = self.report / r["stderr"]
        err.write_text(stderr)
        if self.interactive:
            r["checks"], errors = self.adapter.read_interactive_checks(self.report / r["stdout"])
            if errors:
                r["protocol_errors"] = errors
        else:
            m = self.harness.STATISTICS.search(stderr)
            if m:
                r["statistics"] = obs.statistics(self.harness, m[0])
            if outcome == "UNKNOWN":
                r["reason"] = r["verdict"].removeprefix("UNKNOWN ")
        if replay:
            r["matches_original"] = True
            if outcome in obs.GAPS:
                r["diagnostics"] = self.harness.read_diagnostics(err)
        if self.interactive or replay:
            self.adapter.attach_readable(r, self.report, self.interactive)
        if self.metadata and not replay:
            r.update(logic=self.metadata["logics"][name], input_sha256=self.metadata["input_sha256"][name])
        return r

    def normalized(self):
        return obs.observe(assets, self.frozen, self.report, self.checker, SOURCE)

    def batch(self, partial=PARTIAL, reject=REJECT):
        self.select(["a.smt2", "b.smt2", "c.smt2"], "proofs")
        a, b, c = self.names
        self.scored = [self.row(2, c, "PARTIAL 1\n", STATS + "\n", 3, "PARTIAL"),
                       self.row(1, b, "UNKNOWN timeout\n", "", 5, "UNKNOWN"),
                       self.row(0, a, "REJECT\n", STATS + "\n", 1, "REJECT")]
        jsonl(self.report / "results.jsonl", self.scored)
        self.replays = [self.row(1, a, "REJECT\n", STATS + "\n" + reject, 1, "REJECT", True),
                        self.row(0, c, "PARTIAL 1\n", STATS + "\n" + partial, 3, "PARTIAL", True)]
        jsonl(self.report / "diagnostics.jsonl", self.replays)
        put(self.report / "exits.json", dict(run=0, diagnose=0))

    def session(self, code=3, outcome="PARTIAL", out=None, err=None):
        self.select(["a.smt2", "b.smt2"], "fstar-build")
        out = "sat\n" + session_out("PARTIAL 1", 1) + "unknown\n" + session_out("ACCEPT", 0) if out is None else out
        err = STATS + "\n" + PARTIAL + STATS + "\n" + ACCEPT if err is None else err
        self.scored = [self.row(1, self.names[1], '(error "unsupported")\n', "", 2, "ERROR"),
                       self.row(0, self.names[0], out, err, code, outcome)]
        jsonl(self.report / "results.jsonl", self.scored)
        put(self.report / "exits.json", dict(run=1, diagnose=None))

    def test_completion_order_and_replays(self):
        self.batch()
        result = self.normalized()
        a, b, c = result["queries"]
        self.assertEqual([a["path"], b["path"], c["path"]], self.names)
        self.assertEqual(a["stage"], "proof-entry")
        self.assertEqual(a["raw"], "diagnostic-logs/000001.stderr")
        self.assertEqual(c["raw"], "diagnostic-logs/000000.stderr")
        self.assertEqual([q["eligible"] for q in (a, b, c)], [True, False, True])
        self.assertEqual(c["evidence"]["code"], 3)
        self.assertIn("  premise #0: holds(true)", c["families"][0]["representative"])
        self.assertEqual(result["artifacts"][c["raw"]], obs.digest(self.report / c["raw"]))
        self.assertEqual(result["attempted"], 3)

    def test_session_ordinals_and_independent_error(self):
        self.session()
        result = self.normalized()
        self.assertTrue(result["complete"])
        self.assertEqual(result["counts"], {"PARTIAL": 1, "ERROR": 1})
        self.assertEqual([(q["checkIndex"], q["unsatOrdinal"], q["verdict"], q["eligible"]) for q in result["queries"]],
                         [(1, None, "SAT", False), (2, 1, "PARTIAL 1", True), (3, None, "UNKNOWN", False),
                          (4, 2, "ACCEPT", False)])
        self.assertEqual(result["queries"][1]["families"][0]["count"], 1)
        self.assertNotIn("evidence", result["queries"][1])  # session exit is not a batch PARTIAL exit

    def test_partial_session_timeout_has_no_targets(self):
        self.session(code=None, outcome="TIMEOUT")
        self.assertFalse(any(q["eligible"] for q in self.normalized()["queries"]))

    def test_corrupt_callback_stats(self):
        self.session(out=session_out("PARTIAL 1", 2), outcome="PROTOCOL_ERROR", err=STATS + "\n" + PARTIAL)
        self.assertFalse(any(q["eligible"] for q in self.normalized()["queries"]))

    def test_lost_readable_callback(self):
        self.session(err=STATS + "\n" + PARTIAL + STATS + "\n" + ACCEPT.split("readable\tend")[0])
        self.assertFalse(any(q["eligible"] for q in self.normalized()["queries"]))

    def test_truncated_representative_and_nonrule_reject(self):
        self.batch(partial=PARTIAL.replace("holds(true)", "holds(<...depth>)"), reject=REJECT.replace("proof-entry", "missing-root"))
        q = self.normalized()["queries"]
        self.assertFalse(any(c["eligible"] for c in q))
        self.assertTrue(q[2]["familiesComplete"])  # full machine rows, no usable example

    def test_replay_disagreement(self):
        self.batch()
        self.replays[1] = self.row(0, "c.smt2", "SAT\n", "", 4, "SAT", True)
        self.replays[1]["matches_original"] = False
        jsonl(self.report / "diagnostics.jsonl", self.replays)
        q = self.normalized()["queries"]
        self.assertTrue(q[0]["eligible"])
        self.assertFalse(q[2]["eligible"])

    def test_wrong_exit_limits_mode_and_binary(self):
        self.batch()
        path = self.report / "selection.json"
        original = obs.document(path)
        for field, value in [("solver_timeout_ms", 11), ("memory_limit_mb", 0), ("interactive", 0),
                             ("readable", True), ("checker_version", "other")]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                put(path, dict(original, **{field: value}))
                self.normalized()
        put(path, original)
        put(self.report / "exits.json", dict(run=1, diagnose=0))
        with self.assertRaisesRegex(ValueError, "exit"):
            self.normalized()
        put(self.report / "exits.json", dict(run=0, diagnose=0))
        self.checker.write_bytes(b"substitute")
        with self.assertRaisesRegex(ValueError, "checker"):
            self.normalized()

    def test_missing_duplicate_row_or_wrong_log_membership(self):
        self.batch()
        for rows in (self.scored[:-1], self.scored + [self.scored[0]], [dict(self.scored[0], stdout="../stolen"), *self.scored[1:]]):
            with self.assertRaises(ValueError):
                jsonl(self.report / "results.jsonl", rows)
                self.normalized()
        jsonl(self.report / "results.jsonl", self.scored)
        path = self.report / self.scored[0]["stdout"]
        copy = self.tmp / "external"
        path.rename(copy)
        path.symlink_to(copy)
        with self.assertRaisesRegex(ValueError, "noncanonical"):
            self.normalized()
        path.unlink()
        copy.rename(path)
        (self.report / "logs/unused").touch()
        with self.assertRaisesRegex(ValueError, "logs"):
            self.normalized()

    def test_changed_manifest_or_frozen_input(self):
        self.select(["a.smt2"], "qfff")
        r = self.row(0, "a.smt2", "ACCEPT\n", STATS + "\n", 0, "ACCEPT")
        jsonl(self.report / "results.jsonl", [r])
        put(self.report / "exits.json", dict(run=0, diagnose=None))
        self.assertEqual(self.normalized()["counts"], {"ACCEPT": 1})
        with (self.report / "input-manifest.json").open("a") as f:
            f.write("\n")
        with self.assertRaisesRegex(ValueError, "manifest"):
            self.normalized()
        (self.root / "a.smt2").write_text("(assert false)\n")
        with self.assertRaisesRegex(ValueError, "frozen inputs"):
            self.normalized()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--assets", type=Path, required=True)
    assets = p.parse_args().assets
    unittest.main(argv=[__file__])
