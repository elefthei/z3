"""Verify a checkpoint's complete archive against its query index, without extracting files."""
import collections
import hashlib
import json
from pathlib import Path
import runpy
import sys
import tarfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify(root):
    metadata = json.loads((root / 'checkpoint.json').read_bytes())
    index = (root / 'queries.jsonl').read_bytes()
    require(digest(index) == metadata['indexSha256'], 'query index checksum mismatch')
    require(digest((root / 'candidate.patch').read_bytes()) == metadata['candidate']['sha256'], 'candidate checksum mismatch')
    rounds = {r['ordinal']: r for r in metadata['rounds']}
    counts = collections.Counter()
    checked = collections.Counter()
    queries = set()
    objects = {}
    for row in map(json.loads, index.splitlines()):
        n, h, size = row['round'], row['sha256'], row['bytes']
        key = (n, row['input'], row['checkIndex'])
        require(n in rounds and key not in queries and row['checkIndex'] >= row['unsatOrdinal'] > 0, 'invalid query binding')
        queries.add(key)
        counts[n] += 1
        method = row['verification']
        require(method in ('native-ff-replay', 'separate-process-verdict-only'), 'unknown verification method')
        if method == 'native-ff-replay':
            require(rounds[n]['cohort'] == 'qfff', 'invalid replay claim')
            checked[n] += 1
        require(size > 0 and objects.setdefault('objects/' + h + '.smt2', size) == size, 'inconsistent object size')
    require(all(counts[n] == r['included'] and checked[n] == r['replayChecked'] for n,r in rounds.items()), 'round totals mismatch')
    require((len(queries), sum(checked.values()), len(objects), sum(objects.values())) ==
            (metadata['queries'], metadata['replayChecked'], metadata['distinctProofs'], metadata['distinctBytes']), 'checkpoint totals mismatch')
    archive = root / 'proofs.tar.xz'
    with archive.open('rb') as f:
        require(hashlib.file_digest(f, 'sha256').hexdigest() == metadata['archiveSha256'], 'archive checksum mismatch')
    producer = Path(__file__).resolve().parents[1] / 'continuous-certificates.py'
    full_term = runpy.run_path(str(producer))['full_term']
    with tarfile.open(archive, 'r|xz') as tar:
        for entry in tar:
            require(entry.isfile() and entry.name in objects and entry.size == objects.pop(entry.name), 'unexpected, duplicate or resized archive member')
            data = tar.extractfile(entry).read()
            require(entry.name == f'objects/{digest(data)}.smt2' and full_term(data, 0, len(data)), 'invalid proof object: ' + entry.name)
    require(not objects, 'missing proof objects')
    print(f"Verified {metadata['queries']} query bindings and all {metadata['distinctProofs']} distinct proof objects.")


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python3 verify.py CHECKPOINT_DIRECTORY')
    verify(Path(sys.argv[1]))
