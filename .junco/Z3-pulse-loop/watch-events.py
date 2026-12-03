#!/usr/bin/env python3
"""Follow the Pulse event DB without logging messages, commands, or tool payloads."""
import json
import sqlite3
import sys
import time
from contextlib import closing
from pathlib import Path


class Monitor:
    def __init__(self):
        self.cursor = 0
        self.session = None
        self.open = {}
        self.warned = set()

    def sample(self, db, now, quiet=300):
        # Read only appended rows; do not deserialize tool I/O or process output.
        rows = db.execute("""SELECT id, session, seq, unixepoch(at), graph, run, node, kind,
            CASE WHEN kind = 'run' THEN json_extract(body, '$.phase') END
            FROM events WHERE id > ? ORDER BY id""", (self.cursor,))
        notices = []
        for self.cursor, session, seq, at, graph, run, node, kind, phase in rows:
            if session != self.session:
                self.session = session
                self.open.clear()
                self.warned.clear()
                notices.append(dict(status='SESSION', session=session))
            key = (graph, node)
            if key in self.warned and kind in ('process', 'tool', 'message', 'step', 'activation'):
                self.warned.remove(key)
                notices.append(dict(status='PROGRESS_RESUMED', session=session, graph=graph,
                                    run=self.open[key][0], node=node, kind=kind, seq=seq))
            if kind == 'activation':
                self.open[key] = (run, at, kind, seq)
            elif kind == 'step':
                self.open.pop(key, None)
            elif kind in ('process', 'tool', 'message') and key in self.open:
                active_run, last, _, _ = self.open[key]
                self.open[key] = (active_run, max(last, at), kind, seq)
            elif kind == 'run' and phase in ('end', 'fail'):
                for k in [k for k, v in self.open.items() if k[0] == graph and v[0] == run]:
                    del self.open[k]
                    self.warned.discard(k)
        for key, (run, at, kind, seq) in self.open.items():
            if now - at >= quiet and key not in self.warned:
                self.warned.add(key)
                notices.append(dict(status='STALL_SUSPECTED', session=self.session, graph=key[0],
                                    run=run, node=key[1], quiet_seconds=int(now-at), last_kind=kind, seq=seq))
        return notices


def follow(path):
    uri = path.as_uri() + '?mode=ro'
    identity = None
    while True:
        stat = path.stat()
        if identity != (stat.st_dev, stat.st_ino):
            identity = (stat.st_dev, stat.st_ino)
            monitor = Monitor()
        # Close the connection between samples so no reader pins the WAL during a build.
        with closing(sqlite3.connect(uri, uri=True)) as db:
            for notice in monitor.sample(db, time.time()):
                print(json.dumps(notice), flush=True)
        time.sleep(30)


if __name__ == '__main__':
    follow(Path(sys.argv[1]).absolute())
