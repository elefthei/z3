"""Offline gates: venv/bin/python -I -B cohorts.check.py --assets A --repo PUB --z3test Z."""

import argparse
import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import cohorts as c


class CohortInputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        a, repo, z = args.assets, args.repo, args.z3test
        cls.ids = c.identity(a, repo, z)
        cls.mods = c.helpers(a)

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()

    def round(self, name):
        d = self.root / name
        d.mkdir(mode=0o700)
        return d

    def freeze(self, rd, cohort, seed, verify=False):
        return c.freeze(args.assets, args.z3test, rd, cohort, seed, self.ids, self.mods, verify)

    def archive(self, logic, names):
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode='w') as stream:
            for i, n in enumerate(names):
                item = tarfile.TarInfo('non-incremental/' + logic + '/' + n)
                content = f'; input {i}\n(set-info :status unsat)\n(assert false)\n'.encode()
                if n == 'link.smt2':
                    item.type, item.linkname = tarfile.SYMTYPE, '/outside.smt2'
                    stream.addfile(item)
                else:
                    item.size = len(content)
                    stream.addfile(item, io.BytesIO(content))
        path = self.root / (logic + '.tar.zst')
        path.write_bytes(self.mods[1].zstandard.ZstdCompressor().compress(buf.getvalue()))
        return path, {'logic': logic, 'sha256': c.digest(path), 'size_bytes': path.stat().st_size,
                      'url': 'https://zenodo.org/api/records/16740866/files/' + logic + '.tar.zst/content'}

    def test_partial_provision_never_replaces_conflicting_tools(self):
        a = self.round('assets')
        dest = a / 'tools'
        c.tools(a, args.repo, True)
        h = dest / 'run_checker_regressions.py'
        inode = h.stat().st_ino
        c.tools(a, args.repo, True)
        self.assertEqual(inode, h.stat().st_ino)
        h.write_bytes(b'conflicting helper')
        with self.assertRaisesRegex(ValueError, 'SHA-256 mismatch'):
            c.tools(a, args.repo, True)
        self.assertEqual(h.read_bytes(), b'conflicting helper')
        (dest / 'subprocess.py').touch()
        with self.assertRaisesRegex(ValueError, 'unexpected or missing'):
            c.tools(a, args.repo, False)
        (dest / 'subprocess.py').unlink()
        h.unlink()
        outside = self.root / 'same-bytes'
        shutil.copyfile(args.assets / 'tools' / 'run_checker_regressions.py', outside)
        os.link(outside, h)
        with self.assertRaisesRegex(ValueError, 'unaliased'):
            c.tools(a, args.repo, True)
        h.unlink()
        h.symlink_to(outside)
        with self.assertRaisesRegex(ValueError, 'noncanonical'):
            c.tools(a, args.repo, True)

    def test_layout_rejects_nonprivate_or_noncanonical_roots(self):
        a = self.round('pulse-discovery-assets')
        with self.assertRaisesRegex(ValueError, 'private sibling'):
            c.layout(a, args.repo, args.z3test)
        a.chmod(0o755)
        with self.assertRaisesRegex(ValueError, 'private directory'):
            c.layout(a, args.repo, args.z3test)
        alias = self.root / 'alias'
        alias.symlink_to(a)
        with self.assertRaisesRegex(ValueError, 'noncanonical'):
            c.absolute(str(alias))

    def test_pin_checks_actual_tracked_bytes_and_modes(self):
        b = self.round('bench')
        def git(*args):
            return c.git(b, *args)
        git('init', '--quiet', '--template=')
        git('remote', 'add', 'origin', c.BENCH_URL)
        adapter = b / c.ADAPTER
        adapter.parent.mkdir()
        adapter.write_bytes(b'trusted')
        inputs = b / 'inputs/fstar-build'
        inputs.mkdir(parents=True)
        inp = inputs / 'fixture.smt2'
        inp.write_bytes(b'(check-sat)\n')
        (b / '.gitignore').write_text('__pycache__/\n')
        git('add', '--all')
        git('-c', 'user.name=Fixture', '-c', 'user.email=fixture@localhost', 'commit', '--quiet', '-m', 'fixture')
        git('sparse-checkout', 'set', '--cone', 'scripts', 'inputs/fstar-build')
        with patch.multiple(c, BENCH=git('rev-parse', 'HEAD').decode().strip(),
                            BENCH_TREE=git('rev-parse', 'HEAD:inputs/fstar-build').decode().strip(),
                            ADAPTER_SHA=c.digest(adapter)):
            c.verify_bench(b)
            git('update-index', '--assume-unchanged', c.ADAPTER)
            adapter.write_bytes(b'altered')
            with self.assertRaisesRegex(ValueError, 'tracked bytes differ'):
                c.verify_bench(b)
            adapter.write_bytes(b'trusted')
            inp.chmod(0o700)
            with self.assertRaises(ValueError):
                c.verify_bench(b)
            inp.chmod(0o600)
            ignored = adapter.parent / '__pycache__'
            ignored.mkdir()
            (ignored / 'run.pyc').touch()
            with self.assertRaises(ValueError):
                c.verify_bench(b)
            shutil.rmtree(ignored)
            other = self.root / 'outside'
            inp.rename(other)
            inp.symlink_to(other)
            with self.assertRaises(ValueError):
                c.verify_bench(b)

    def test_cache_sampling_matches_producer_and_rotates(self):
        sampler = self.mods[1]
        local, uflra = self.archive('UFLRA', [f'{i:02}.smt2' for i in range(24)])
        _, qfbv = self.archive('QF_BV', ['a.smt2'])
        src = self.root / 'source.json'
        src.write_text(json.dumps({'schema_version': 1, 'source': 'pinned fixture', 'license': 'CC-BY-4.0',
                                   'archives': [qfbv, uflra], 'per_logic': {'UFLRA': 10, 'QF_BV': 1}}))
        cache = self.round('cache')
        def download(dest, entry, timeout):
            self.assertEqual(entry, uflra)  # QF_BV is skipped before acquisition.
            shutil.copyfile(local, dest)
        with patch.object(sampler, 'download_archive', side_effect=download) as fetch:
            specs = c.sample_specs(sampler, src, 'QF_BV')[1]
            self.assertEqual(specs, [(uflra, 10)])
            for entry, _ in specs:
                path = c.cached(sampler, cache, entry, True)
                self.assertEqual(path, c.cached(sampler, cache, entry, True))
            self.assertEqual(fetch.call_count, 1)
            with contextlib.redirect_stdout(io.StringIO()):
                sampler.prepare_sample(src, self.root / 'upstream', 'pulse:fixture:2', 60, ['QF_BV'])
        def sample(label, seed):
            out = self.root / label
            c.sampled(sampler, src, out, cache, seed, 'QF_BV')
            return json.loads((out / 'manifest.json').read_bytes())
        baseline = sample('first', 'pulse:fixture:2')
        self.assertEqual(len(baseline['cases']), 10)
        self.assertEqual(baseline, json.loads((self.root / 'upstream/manifest.json').read_bytes()))
        self.assertEqual(baseline, sample('replay', 'pulse:fixture:2'))
        for row in baseline['cases']:
            self.assertEqual((self.root / 'first' / row['path']).read_bytes(),
                             (self.root / 'upstream' / row['path']).read_bytes())
        other = sample('rotated', 'pulse:fixture:8')
        self.assertNotEqual({r['path'] for r in other['cases']}, {r['path'] for r in baseline['cases']})
        path.write_bytes(b'x' * uflra['size_bytes'])
        with self.assertRaisesRegex(ValueError, 'size/SHA-256'):
            c.cached(sampler, cache, uflra, True)
        with self.assertRaisesRegex(ValueError, 'size/SHA-256'):
            sample('corrupt', 'pulse:fixture:2')
        self.assertFalse((self.root / 'corrupt/manifest.json').exists())
        self.assertEqual(path.read_bytes(), b'x' * uflra['size_bytes'])
        path.write_bytes(b'wrong size')
        with self.assertRaisesRegex(ValueError, 'size/SHA-256'):
            c.cached(sampler, cache, uflra, True)
        path.unlink()
        path.symlink_to(local)
        with self.assertRaises(ValueError):
            c.cached(sampler, cache, uflra, True)

    def test_both_sample_rounds_use_full_pinned_strata_on_small_archives(self):
        a, z = self.round('assets'), self.round('z3test')
        cache = a / 'archives'
        cache.mkdir()
        sampler = self.mods[1]
        for cohort, (pinned, skip) in c.sample_sources(args.assets, args.z3test).items():
            spec = sampler.archive_specs(json.loads(pinned.read_bytes()))
            counts = {e['logic']: n for e, n in spec}
            entries = []
            for logic, n in counts.items():
                archive, entry = self.archive(logic, [f'{i:03}.smt2' for i in range(n + 5)])
                entries.append(entry)
                if logic != skip:
                    shutil.copyfile(archive, cache / entry['sha256'])
            source = c.sample_sources(a, z)[cohort][0]
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(c.canonical({'source': 'offline fixture', 'schema_version': 1,
                                            'per_logic': counts, 'archives': entries}))
            rd = self.round(cohort)
            sel = c.freeze(a, z, rd, cohort, 'pulse:fixture:1', {'fixture': True}, self.mods, False)
            self.assertEqual(len(sel['cases']), c.COUNT[cohort])
            self.assertEqual(sel['corpusPath'], '.')
            self.assertEqual(sel['corpusCommit'], c.SOURCE if skip else c.Z3TEST)
            self.assertEqual(sel, c.freeze(a, z, rd, cohort, 'pulse:fixture:1', {'fixture': True}, self.mods, True))
            if skip:
                self.assertEqual(counts['UFLRA'], 10)
                self.assertFalse(any(case['path'].startswith('QF_BV/') for case in sel['cases']))

    def test_unsafe_duplicate_archive_members_make_no_manifest(self):
        sampler = self.mods[1]
        for label, names in [('duplicate', ['a.smt2', 'a.smt2']), ('external', ['link.smt2'])]:
            cache = self.round(label)
            archive, entry = self.archive('UF', names)
            shutil.copyfile(archive, cache / entry['sha256'])
            source = cache / 'manifest.json'
            source.write_text(json.dumps({'schema_version': 1, 'source': 'fixture', 'per_logic': 1, 'archives': [entry]}))
            with self.assertRaises(ValueError):
                c.sampled(sampler, source, cache / 'inputs', cache, 'seed', None)
            self.assertFalse((cache / 'inputs/manifest.json').exists())

    def test_real_fixed_inputs_do_not_rotate_or_rewrite(self):
        for cohort in c.FIXED:
            with self.subTest(cohort=cohort):
                rd = self.round(cohort)
                first = self.freeze(rd, cohort, 'fixed')
                self.assertEqual(len(first['cases']), c.COUNT[cohort])
                self.assertEqual(first, self.freeze(rd, cohort, 'fixed', True))
                second = self.freeze(self.round(cohort + '-again'), cohort, 'different')
                self.assertEqual(first['cases'], second['cases'])
                self.assertEqual(first['manifestSha256'], second['manifestSha256'])
                with self.assertRaisesRegex(ValueError, 'already frozen'):
                    self.freeze(rd, cohort, 'different')

    def test_qfff_real_generator_restart_and_seal(self):
        rd = self.round('generated')
        interrupted = rd / 'prep-incomplete'
        interrupted.mkdir()
        first = self.freeze(rd, 'qfff', 'pulse:fixture:0')
        self.assertTrue(interrupted.exists())
        self.assertEqual(len(first['cases']), 25)
        self.assertEqual(first, self.freeze(rd, 'qfff', 'pulse:fixture:0', True))
        same = self.freeze(self.round('again'), 'qfff', 'pulse:fixture:0')
        self.assertEqual(first['cases'], same['cases'])
        other = self.freeze(self.round('rotated'), 'qfff', 'pulse:fixture:6')
        self.assertNotEqual(first['cases'], other['cases'])
        with self.assertRaises(ValueError):
            self.freeze(rd, 'qfff', 'wrong seed', True)
        seal = rd / 'selection.json'
        raw = seal.read_bytes()
        seal.write_bytes(c.canonical({**first, 'cases': first['cases'][1:]}))
        with self.assertRaisesRegex(ValueError, 'frozen selection changed'):
            self.freeze(rd, 'qfff', 'pulse:fixture:0', True)
        seal.write_bytes(c.canonical({**first, 'root': other['root']}))
        with self.assertRaisesRegex(ValueError, 'unbound preparation root'):
            self.freeze(rd, 'qfff', 'pulse:fixture:0', True)
        seal.write_bytes(raw)
        manifest = Path(first['manifest'])
        doc = json.loads(manifest.read_bytes())
        doc['cases'][0] = doc['cases'][1]
        manifest.write_bytes(c.canonical(doc))
        with self.assertRaisesRegex(ValueError, 'Duplicate manifest'):
            self.freeze(rd, 'qfff', 'pulse:fixture:0', True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('assets', 'repo', 'z3test'):
        parser.add_argument('--' + key, type=c.absolute, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    unittest.main(argv=[sys.argv[0]])
