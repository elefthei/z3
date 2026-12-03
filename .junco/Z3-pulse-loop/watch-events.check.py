"""Deterministic stall, recovery, completion and session-boundary checks."""
import runpy
import sqlite3
from pathlib import Path


monitor = runpy.run_path(str(Path(__file__).with_name('watch-events.py')))['Monitor']()
db = sqlite3.connect(':memory:')
db.execute('CREATE TABLE events (id INTEGER PRIMARY KEY, session, seq, at, graph, run, node, kind, body)')


def event(seq, second, kind, node, session='a', phase=None):
    body = '{}' if phase is None else '{"phase":"' + phase + '"}'
    db.execute("INSERT INTO events VALUES (NULL, ?, ?, datetime(?, 'unixepoch'), 1, ?, ?, ?, ?)",
               (session, seq, second, 1 if kind in ('activation', 'step', 'run') else None, node, kind, body))


event(1, 0, 'activation', 'Regress')
event(2, 290, 'process', 'Regress')
event(3, 500, 'message', 'Developer')
assert [n['status'] for n in monitor.sample(db, 589)] == ['SESSION']
alert, = monitor.sample(db, 590)
assert (alert['status'], alert['node'], alert['last_kind'], alert['seq']) == ('STALL_SUSPECTED', 'Regress', 'process', 2)
assert not monitor.sample(db, 591)
event(4, 600, 'tool', 'Regress')
assert [n['status'] for n in monitor.sample(db, 601)] == ['PROGRESS_RESUMED']
event(5, 605, 'step', 'Regress')
assert not monitor.sample(db, 1000)
event(6, 1001, 'activation', 'Old')
event(1, 1100, 'activation', 'New', 'b')
assert [n['status'] for n in monitor.sample(db, 1399)] == ['SESSION']
event(2, 1400, 'run', None, 'b', 'fail')
assert not monitor.sample(db, 1800)
print('Stall threshold, independent nodes, recovery, terminal steps, session reset and failed runs passed.')
