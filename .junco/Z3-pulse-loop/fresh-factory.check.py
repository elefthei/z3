"""Exercise the filesystem boundary in a disposable directory; never touch a service."""
import os
from pathlib import Path
import runpy
import tempfile

reset = runpy.run_path(str(Path(__file__).with_name('fresh-factory.py')))['reset']
with tempfile.TemporaryDirectory() as d:
    root = Path(d) / 'runtime'
    repo = Path(d) / 'private-proof-source'
    fd = reset(root, repo)
    (root/'state/trace.sqlite').write_bytes(b'old')
    (repo/'old-proof.fst').touch()
    try:
        reset(root, repo)
        raise AssertionError('erased concurrent run')
    except BlockingIOError:
        pass
    assert (repo/'old-proof.fst').exists()
    os.close(fd)
    fd = reset(root, repo)
    assert not (repo/'old-proof.fst').exists() and not (root/'state/trace.sqlite').exists()
    os.close(fd)
    (repo/'.factory-source').write_text('unrelated')
    try:
        reset(root, repo)
        raise AssertionError('erased unrelated checkout')
    except ValueError:
        pass
    assert (repo/'.factory-source').read_text() == 'unrelated'
print('Fresh run removed prior proof and trace; concurrent/foreign state refused.')
