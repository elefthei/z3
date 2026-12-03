import assert from 'node:assert/strict';
import { randomUUID } from 'node:crypto';
import { lstat, readFile, realpath, rename, unlink, writeFile } from 'node:fs/promises';
import { dirname, join, relative } from 'node:path';
import { readBranchBasis } from './branch-basis.ts';
import type { BranchRequest, Request } from './certification.ts';
import { branchName, digest, type Publisher } from './publication.ts';
import { evidenceBytes, StateConflict, type Paths } from './state.ts';
import { publish, reconcile, type Receipt } from './transaction.ts';

// Only the surrounding native-evidence fixture supplies requests. The transaction always calls the real certifier.
export async function checkForkTransaction(pub:Publisher,p:Paths,r:BranchRequest,signal?:AbortSignal) {
  assert.ok(pub.isFixture && pub.pr===null && pub.repo===p.repo && pub.state===p.state && dirname(p.repo)===dirname(p.state));
  const run=join(p.state,'runs',String(r.iteration)), dir=join(run,'publication'), request=join(dir,'request.json'), intent=join(dir,'intent.json'), receipt=join(dir,'receipt.json');
  const read=async(path:string)=>JSON.parse((await readFile(path)).toString());
  const absent=(path:string)=>assert.rejects(lstat(path),{code:'ENOENT'});
  const original=await read(request);assert.deepEqual(original,r);assert.equal(r.version,2);assert.deepEqual(r.claims,[]);
  const {basis}=readBranchBasis(p,r.iteration,r.basisHash);
  const prior=await pub.binding(),initial=await pub.observed(signal);
  assert.equal(prior.head,r.H);assert.equal(initial.H,r.H);assert.ok(prior.iteration<r.iteration);await absent(intent);await absent(receipt);
  async function replace(path:string,content:Buffer|string|null,during:()=>Promise<void>) {
    // Never edit a deployed corpus, checker, or checkout as a side effect of a negative fixture.
    const under=(root:string)=>{const rel=relative(root,path);return rel && !rel.startsWith('../') && rel!=='..';};
    assert.ok(under(p.state) || (dirname(p.corpus)===dirname(p.state) && under(p.corpus)),`Not fixture-owned: ${path}`);
    assert.equal(await realpath(path),path);const st=await lstat(path);assert.ok(st.isFile() && st.nlink===1);
    const saved=`${path}.fixture-${randomUUID()}`;await rename(path,saved);
    try {
      if(content!==null) await writeFile(path,content,{flag:'wx',mode:st.mode&0o777});
      await during();
    } finally {if(content!==null) await unlink(path);await rename(saved,path);}
  }
  const staged=(req:Request=r,s?:AbortSignal)=>publish(pub,p,req,s,undefined,()=>true);
  const invalid=async(req:Request=r)=>{await assert.rejects(staged(req,signal),StateConflict);};
  const rawPush=pub.push,rawPull=pub.pull,send=rawPush.bind(pub);let pushes=0,pulls=0;
  const stop=new AbortController();let admitted=false;
  pub.pull=async(...args)=>{pulls++;return rawPull.apply(pub,args);};
  pub.push=async(c,h,s)=>{
    pushes++;assert.ok(admitted,'An unverified or unstaged request reached Git push');
    await send(c,h,s);stop.abort();throw Error('Local transport lost the response after accepting the push');
  };
  try {
    // Losing only request.json between the private CAS and Leader staging must never authorize reconciliation to push.
    await replace(request,null,async()=>{assert.deepEqual(await reconcile(pub,p,signal),r);await absent(request);await absent(intent);});
    assert.deepEqual(await reconcile(pub,p,signal),r);
    await assert.rejects(publish(pub,p,r,signal),/Inactive Leader/);
    await assert.rejects(publish(pub,p,r,signal,async()=>assert.fail('Injectable verifier used for v2'),()=>true),/Unbound publisher or verifier/);
    const {version,kind,basisHash,afterOut,claims,...v1}=r;
    await replace(request,JSON.stringify(v1),()=>invalid(v1));
    for(const bad of [{...r,P:'0'.repeat(40)}, {...r,tree:'0'.repeat(40)}, {...r,evaluator:'0'.repeat(64)}, {...r,afterOut:join(run,'after')}, {...r,pr:7}]) {
      assert.notDeepEqual(bad,r);await replace(request,JSON.stringify(bad),()=>invalid(bad as Request));
    }
    const journal=join(run,'branch-import.json'),j=await read(journal);
    await replace(journal,JSON.stringify({...j,timestamp:j.timestamp-1}),invalid);
    await replace(join(r.afterOut,'proofs','logs','000000.stderr'),'changed raw control log\n',invalid);
    if(basis.kind==='regression-target') {
      const selectionPath=join(run,'discovery','selection.json'), selection=await read(selectionPath);
      await replace(selectionPath,JSON.stringify({...selection,seed:selection.seed+':substituted'}),invalid);
      if(selection.manifest!==null) {
        assert.equal(digest(evidenceBytes(selection.manifest)),selection.manifestSha256);
        await replace(selection.manifest,'{"cases":[]}\n',invalid);
      }
      const offer=await read(join(run,'discovery','offer.json'));
      const w=offer.offered.find((w:{id:string})=>w.id===basis.id);assert.ok(w);
      const input=join(selection.root,w.path);assert.equal(digest(evidenceBytes(input)),basis.inputSha256);
      await replace(input,'(check-sat)\n',invalid);
    } else {
      await replace(join(basis.verifiedAttempt,'request.json'),null,invalid);
      await replace(join(r.beforeOut,'build.log'),'synthetic compiler error\n',invalid);
    }
    await absent(intent);await absent(receipt);assert.equal(pushes,0);assert.equal((await pub.observed()).H,r.H);
    assert.notEqual(r.H,r.M);await assert.rejects(send(r.M,'0'.repeat(40)));assert.equal((await pub.observed()).H,r.H);

    admitted=true;await assert.rejects(staged(r,signal?AbortSignal.any([signal,stop.signal]):stop.signal),{name:'AbortError'});
    assert.equal(pushes,1);const t=await read(intent);assert.equal((await pub.observed()).H,t.publicCommit);
    assert.deepEqual(await pub.binding(),prior);await absent(receipt);
    await replace(intent,JSON.stringify({...t,basisHash:'0'.repeat(64)}),async()=>{await assert.rejects(reconcile(pub,p,signal),StateConflict);await absent(receipt);});
    assert.equal(await reconcile(pub,p,signal),undefined);
    const got:Receipt=await read(receipt);assert.deepEqual(got,t);assert.equal(got.version,2);assert.equal(got.pr,null);assert.equal(got.branch,branchName);assert.deepEqual(got.claims,[]);
    assert.ok(got.version===2);assert.equal(got.kind,r.kind);assert.equal(got.basisHash,r.basisHash);assert.equal(got.privateCommit,r.privateCommit);assert.equal(got.privateTree,r.tree);
    if(got.kind==='regression-target') {assert.match(got.afterDiscoveryHash!,/^[a-f0-9]{64}$/);assert.ok(got.promotedBound);}
    assert.equal((await pub.binding()).head,got.publicCommit);assert.notEqual(got.privateCommit,got.publicCommit);
    assert.deepEqual(await staged(r,signal),got);assert.equal(pushes,1);assert.equal(pulls,0);
    assert.equal(await pub.text(['show','-s','--format=%P%n%T',got.publicCommit]),`${got.publicParent}\n${got.tree}`);
    const files=(await pub.text(['diff','--name-only',got.publicParent,got.publicCommit])).split('\n');
    assert.ok(files.length && files.every(n=>/^fstar\/Z3\w+\.fst$/.test(n)));
    const msg=await pub.text(['show','-s','--format=%B',got.publicCommit]);
    assert.ok(msg.includes(`Branch basis SHA-256: ${r.basisHash}`));assert.match(msg,/; 242 control cases attempted/);
    assert.ok(msg.includes(r.kind==='build-repair'?'repaired inherited checker build':'selected native witness improved'));
    assert.doesNotMatch(msg,/PR:|\.smt2|\.fst\b|certified formula|all of Z3|\/runs\/|failed to prove/i);assert.ok(!msg.includes(p.state) && !msg.includes(p.repo));
    return got;
  } finally {pub.push=rawPush;pub.pull=rawPull;}
}
