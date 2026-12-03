"""Run with PULSE_CERTIFICATE_Z3 set. No campaign state, prior terms, or network."""
import hashlib
import os
from pathlib import Path
import runpy
import tempfile
import time

m=runpy.run_path(str(Path(__file__).with_name('continuous-certificates.py')))
for source in (b'(include "another.smt2")(check-sat)',b'(set-option :regular-output-channel "leak")(check-sat)',
               b'(check-sat)(exit)(assert false)',b'(|include| "secret")(check-sat)',b'#| ( |#(check-sat)'):
    try:
        m['commands'](source)
    except m['CaseIssue']:
        pass
    else:
        raise AssertionError('unsafe source admitted')
try:
    m['transcript'](b'nonce:1:check\nunsat\nnonce:1:result\nunsat\nnonce:1:proof\nnonce:0:done\n',b'nonce',1,['unsat'],False)
except m['CaseIssue']:
    pass
else:
    raise AssertionError('UNSAT text was recorded as a proof')
assert not m['full_term'](b'((proof (asserted false)))(',0,27)
exe=Path(os.environ['PULSE_CERTIFICATE_Z3']); rules,restrict=m['sandbox'](exe)
try:
    with tempfile.TemporaryDirectory() as tmp:
        rd=Path(tmp)/'0'/'work'; rd.mkdir(parents=True); (rd/'objects').mkdir(); objects={}; row={'interactive':True}
        source=b'''(set-logic QF_UF)(declare-const |p();| Bool)(assert |p();|)
        (echo "unsat; ) "" (include fake)")(check-sat) ; (check-sat)
        (push 1)(assert (not |p();|))(check-sat)(pop 1)
        (check-sat-assuming ((not |p();|)))(check-sat)(exit)'''
        m['measure'](exe,restrict,rd,0,objects,source,False,time.monotonic()+60,row)
        q=row['queries']; assert [v['status'] for v in q]==['sat','proved','proved','sat']
        assert [(v['checkIndex'],v['unsatOrdinal']) for v in q if 'unsatOrdinal' in v]==[(2,1),(3,2)]
        for v in [q[1],q[2]]:
            data=(rd/v['artifact']).read_bytes()
            assert b'(proof' in data and v['sha256']==hashlib.sha256(data).hexdigest() and v['bytes']==len(data)
            assert v['verification']=='separate-process-verdict-only'
        # A fresh execution, not a proof cache hit. Equal output needs only one inode.
        second=Path(tmp)/'1'/'work'; second.mkdir(parents=True); (second/'objects').mkdir(); repeated={}
        m['measure'](exe,restrict,second,1,repeated,source,False,time.monotonic()+60,{'interactive':True})
        assert objects==repeated and all((rd/'objects'/h).samefile(second/'objects'/h) for h in objects)
finally:
    os.close(rules)
