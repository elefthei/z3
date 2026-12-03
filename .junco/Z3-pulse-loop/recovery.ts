import { lstat, mkdir, readdir, realpath } from 'node:fs/promises';
import { basename, dirname, join } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { evaluatorIdentity, failedBuildEvidence, forkPaths, regress } from './evaluation.ts';
import { Publisher, type Parent, atomicJson, check, digest, oid } from './publication.ts';
import { current, evidenceBytes, ownedDirectory, type Paths } from './state.ts';
import { recoveryLemma } from './recovery-verify.ts';

export type Recovery = Parent & {pr:number|null;evaluator:string;out:string;dir:string;file:string;line:number;name:string;source:string;diagnostic:string;cache?:string;priorDiagnostic?:string};
const exists=(path:string)=>lstat(path).then(()=>true,(e:NodeJS.ErrnoException)=>{if(e.code!=='ENOENT')throw e;return false;});
const json=async(path:string)=>JSON.parse(evidenceBytes(path).toString());
const evidenceRoot=(p:Paths,t:Parent)=>join(p.state,'proof-recovery',oid(t.H),oid(t.M),oid(t.P));

/** Parse only a strict compiler obligation in a named, implemented lemma. Infrastructure errors are not proofs. */
export function proofDiagnostic(log:string, sourceFor:(module:string)=>string) {
  const plain=log.replace(/\x1b\[[0-9;]*[A-Za-z]/g,'');
  const fatal=[...plain.matchAll(/^\s*\|?\s*F\*(?: verification|\/Pulse regressions) failed: (Z3[A-Za-z0-9_]+\.fst)\s*$/gm)];
  const errors=[...plain.matchAll(/^\* Error (\d+) at (Z3[A-Za-z0-9_]+\.fst)\((\d+),\d+-\d+,\d+\):\s*$/gm)];
  check(fatal.length===1 && errors.length===1 && (plain.match(/^\* (?:Error|Fatal)\b/gm)??[]).length===1 &&
    fatal[0]![1]===errors[0]![2] && fatal[0]!.index!>errors[0]!.index!,'Not one strict F* proof failure in a registered checker module');
  const m=errors[0]!,module=m[2]!,source=sourceFor(module),line=Number(m[3]),lines=source.split('\n');
  check(line>0 && line<=lines.length,'Compiler error range outside source');
  const error=plain.slice(m.index!+m[0].length,fatal[0]!.index),goal=/^\s*- Failed to prove:\s*([^\r\n]{1,512})\s*$/m.exec(error)?.[1];
  check(goal && /^[\x20-\x7e]+$/.test(goal) && !/https?:|\/home\/|\/btrfs\//.test(goal),'Compiler did not identify a printable proof obligation');
  let i=line-1;for(;i>=0 && !/^(?:let(?:\s+rec)?|and)\s+([A-Za-z_][\w']*)\b/.test(lines[i]!);i--){/* walk to the enclosing implementation */}
  const decl=/^(?:let(?:\s+rec)?|and)\s+([A-Za-z_][\w']*)\b/.exec(lines[i]??'');
  check(decl && /:\s*(?:FStar\.Pervasives\.)?Lemma\b/.test(lines.slice(i,line).join('\n')),'Failed obligation is not in a named Lemma implementation');
  const name=module.slice(0,-4)+'.'+decl[1];
  check(error.split('\n').some(s=>s.startsWith(name+', profiled FStarC.TypeChecker.Tc.process_one_decl:')),'Compiler declaration name does not match failed source range');
  const diagnostic=`F* Error ${m[1]} at ${module}:${line}; failed to prove: ${goal.trim()}${error.includes('The SMT query timed out')?' (SMT query timed out)':''}`;
  const file='fstar/'+module;
  return {file,line,name,source:recoveryLemma(source,file,name,line),diagnostic};
}

/** Persist only a local pointer; publication must still park on the failed rebased baseline. */
export async function rememberRebaseFailure(p:Paths,t:Parent,out:string){
  const root=evidenceRoot(p,t); await mkdir(root,{recursive:true,mode:0o700});check(await realpath(root)===root,'Aliased recovery directory');
  await atomicJson(join(root,'rebase-failure.json'),{...t,out});
}
async function failurePath(state:string,out:string,parent:string,evaluator?:string) {
  const baseline=join(state,'baseline',oid(parent)),dir=dirname(out);
  if(dirname(dir)===baseline && /^[0-9a-f]{64}$/.test(basename(dir)) && /^attempt-[A-Za-z0-9]+$/.test(basename(out))) {
    check(evaluator===undefined || basename(dir)===evaluator,'Failed baseline evaluator directory changed');
    check(!await exists(join(dir,'complete.json')),'Failed baseline has a completion marker');
  } else check(out.startsWith(state+'/') && /^runs\/[1-9]\d*\/publication\/pair-[A-Za-z0-9]+\/before$/.test(out.slice(state.length+1)),
    'Failure outside private baseline or rebased paired verification');
  check(!(ownedDirectory(out,true).mode & 0o077),'Untrusted failed build directory');
}
async function diagnose(pub:Publisher,out:string,parent:string,upstream:string,evaluator:string,sealed:boolean,signal?:AbortSignal) {
  const tree=oid(await pub.text(['rev-parse',`${oid(parent)}^{tree}`],pub.repo,signal));
  const red=await failedBuildEvidence(out,parent,tree,upstream,evaluator,true);
  check(red,'Not one attributable strict native F* failure');
  if(parent!==upstream)check(await pub.text(['ls-tree',parent,'--',red.file],pub.repo,signal)===
    await pub.text(['ls-tree',upstream,'--',red.file],pub.repo,signal),'Failing proof differs from official trunk');
  const seal=join(out,'failed-build.json');
  if(sealed || await exists(seal))check(evidenceBytes(seal).equals(Buffer.from(red.inventory)),'Failed-build inventory changed');
  return proofDiagnostic(red.log,n=>{check('fstar/'+n===red.file,'Ambiguous failure output');return red.source;});
}
/** Historical input only: reconstruct a retained compiler failure; never stamp it with today's evaluator. */
export async function readFailure(pub:Publisher,out:string,parent:string,upstream:string,evaluator:string,signal?:AbortSignal) {
  await failurePath(pub.state,out,parent,evaluator);
  return diagnose(pub,out,parent,upstream,evaluator,false,signal);
}
async function inherited(p:Paths,pub:Publisher,t:Parent,r:Recovery,signal?:AbortSignal) {
  if(!await pub.text(['diff','--name-only',t.M,t.P,'--','.',':(exclude).junco/Z3-pulse-loop/**'],pub.repo,signal))return;
  // An unchanged lemma can fail because a dependency changed. Retain one independent cold reproduction.
  let dir=p.state;
  for(const name of ['proof-reproductions',oid(t.H),oid(t.M),oid(t.P)]) {
    dir=join(dir,name);
    if(!await exists(dir))await mkdir(dir,{mode:0o700});
    check(!(ownedDirectory(dir,true).mode & 0o077),'Untrusted upstream reproduction root');
  }
  const attempt=join(dir,r.evaluator),w=join(attempt,'input'),out=join(attempt,'build'),fresh=!await exists(attempt);
  if(fresh)await mkdir(attempt,{mode:0o700});
  check(!(ownedDirectory(attempt,true).mode & 0o077),'Aliased upstream reproduction directory');
  if(fresh) {
    await mkdir(w,{mode:0o700});await pub.git(['init','-q','--template='],w);
    await pub.git(['fetch','--depth=1','--no-tags','--no-recurse-submodules','--',pub.repo,t.M],w,undefined,signal);
    await pub.git(['switch','--detach','--no-overwrite-ignore','FETCH_HEAD'],w);
  }
  ownedDirectory(w,true);
  check(await pub.text(['rev-parse','--show-toplevel','--absolute-git-dir','HEAD'],w,signal)===`${w}\n${join(w,'.git')}\n${t.M}` &&
    !await pub.text(['status','--porcelain','--ignored','--untracked-files=all'],w,signal),'Official reproduction checkout changed');
  const mp={...p,worktree:w,reviewedUpstream:t.M},mid=await evaluatorIdentity(mp,signal);
  if(fresh)check(!await regress(mp,out,signal),'Official trunk builds: the rebased proof failure is not established upstream');
  const official=await diagnose(pub,out,t.M,t.M,mid,true,signal);
  check(official.name===r.name && official.file===r.file && official.diagnostic===r.diagnostic,'Official trunk does not reproduce the same proof failure');
}
/** Current-evaluator diagnosis, independent of any author grant, publisher checkout HEAD or public ref probe. */
export async function authenticateFailure(p:Paths,pub:Publisher,t:Parent,out:string,signal?:AbortSignal):Promise<Recovery> {
  signal?.throwIfAborted();
  const fp=await forkPaths(p,pub,t,signal),bind=await pub.binding();
  await failurePath(p.state,out,t.P);
  const id=(await json(join(out,'build.json'))).evaluator;
  await failurePath(p.state,out,t.P,id);
  const result=await diagnose(pub,out,t.P,t.M,id,true,signal);
  check(await evaluatorIdentity({...fp,worktree:join(out,'source')},signal)===id,'Failed build is not from the current evaluator');
  const r={...t,pr:pub.pr,evaluator:id,out,dir:join(evidenceRoot(p,t),'direct-edit',id),...result};
  await inherited(fp,pub,t,r,signal);
  check(isDeepStrictEqual(await pub.binding(),bind) && await pub.text(['rev-parse',`refs/pulse/parents/${t.H}/${t.M}`],pub.repo,signal)===t.P,'Local authority changed during diagnosis');
  return r;
}
export async function ensureNoRecovery(p:Paths,t:Parent){
  const root=join(evidenceRoot(p,t),'direct-edit');
  if(await exists(root)){
    check(await realpath(root)===root,'Aliased recovery workspace');
    check(!(await readdir(root)).some(n=>/^[0-9a-f]{64}(?:-[0-9a-f]{64})?$/.test(n)),'Pending private proof review; refusing to start another cycle');
  }
}

/** The operator may use the new editor once after a completed, rejected JSON proposal.
 * An interrupted or verified attempt still requires review; starting the service is not a waiver. */
export async function previousDiagnostic(r:Recovery):Promise<string|undefined>{
  const root=dirname(dirname(r.dir));
  if(!await exists(root))return;
  const previous=(await readdir(root)).filter(n=>/^[0-9a-f]{64}$/.test(n));
  if(!previous.length)return;
  check(previous.length===1 && previous[0]===r.evaluator,'Legacy proof attempt has a different or ambiguous evaluator');
  const dir=join(root,r.evaluator), old=await json(join(dir,'request.json'));
  const {source,...request}=r;
  check(isDeepStrictEqual(old,{...request,dir,sourceSha256:digest(source)}),'Legacy proof request does not match the retained failure');
  check(await exists(join(dir,'result.json')),'Unfinished private proof attempt; operator review required');
  const result=await json(join(dir,'result.json'));
  check(result.status==='rejected' && result.ciPass===false && result.pr===r.pr && result.H===r.H && result.M===r.M && result.P===r.P && result.evaluator===r.evaluator && result.failedOut===r.out && result.out===join(dir,'after'),'Legacy proof review is not a matching rejection');
  let edits='';
  if(result.patch){
    check(result.patch===join(dir,'attempt.patch'),'Previous patch path is not bound to this review');
    const patch=evidenceBytes(result.patch);
    check(digest(patch)===result.patchSha256,'Previous candidate patch changed');
    edits=patch.toString().split('\n').filter(l=>/^[-+][^+-]/.test(l)).join('\n').slice(0,1024);
  }
  if(!await exists(join(result.out,'build.json')))return 'The previous proposal was rejected before the independent checker build.';
  const build=await json(join(result.out,'build.json')),log=evidenceBytes(join(result.out,'build.log'));
  check(build.sha===r.P && build.tree===result.tree && build.evaluator===r.evaluator && digest(log)===build.build_log_sha256,'Previous verified tree or build evidence changed');
  const plain=log.toString().replace(/\x1b\[[0-9;]*[A-Za-z]/g,'');
  const err=/^\* Error (\d+) at (Z3\w+\.fst)\((\d+),\d+-\d+,\d+\):/m.exec(plain);
  if(!err)return 'The previous proposal did not pass the full build and corpus.';
  const decl=/^(Z3\w+\.\w+), profiled FStarC.TypeChecker.Tc.process_one_decl:/m.exec(plain.slice(err.index))?.[1];
  const verified=plain.split('\n').includes(`Verified module: ${basename(r.file,'.fst')}`);
  return `Previous candidate (not applied here): ${verified?'the originally failing module verified; ':''}F* Error ${err[1]} at fstar/${err[2]}:${err[3]}${decl?` in ${decl}`:''}. Inspect the related sources. Protected tests must remain intact.${edits?`\nPrevious edit:\n${edits}`:''}`;
}

/** Reuse authenticated baseline evidence instead of building the same failed parent after restart. */
export async function retainedRecovery(p:Paths,pub:Publisher,t:Parent,signal?:AbortSignal){
  await ensureNoRecovery(p,t);
  if(!await exists(evidenceRoot(p,t)))return null;
  const r=await recoveryInput(p,pub,t,undefined,signal);
  check(r,'Retained recovery lacks a matching failed baseline; operator review required');
  return r;
}
export async function recoveryInput(p:Paths,pub:Publisher,t:Parent,out:string|undefined,signal?:AbortSignal):Promise<Recovery|null>{
  signal?.throwIfAborted();check(p.repo===pub.repo && p.state===pub.state && p.reviewedUpstream===t.M,'Unbound proof recovery');current(p);
  // Do not run another evaluator fingerprint or select an agent on the ordinary successful path.
  if(out && (await json(join(out,'build.json'))).exit_code===0)return null;
  await ensureNoRecovery(p,t);
  const bind=await pub.binding();check(bind.head===t.H && bind.pr===pub.pr && bind.seed===p.base && await pub.text(['rev-parse',`refs/pulse/parents/${oid(t.H)}/${oid(t.M)}`])===oid(t.P),'Recovery head/parent does not match publisher binding');
  check(await pub.text(['rev-parse','HEAD'])===t.P,'Publisher did not retain the active rebased parent checkout');
  const id=await evaluatorIdentity({...p,worktree:p.repo},signal),base=join(p.state,'baseline',t.P,id),root=evidenceRoot(p,t),dir=join(root,'direct-edit',id);
  let candidates:string[];
  if(out)candidates=[out];else if(await exists(join(root,'rebase-failure.json'))){
    const pointer=await json(join(root,'rebase-failure.json'));check(pointer.H===t.H && pointer.M===t.M && pointer.P===t.P,'Stale publication failure pointer');candidates=[pointer.out];
  }else{
    if(!await exists(base) || await exists(join(base,'complete.json'))) return null;
    candidates=(await readdir(base)).filter(n=>/^attempt-[A-Za-z0-9]+$/.test(n)).sort().map(n=>join(base,n));
  }
  let selected:Recovery|undefined;
  for(const path of candidates){
    await failurePath(p.state,path,t.P,id);
    if(!await exists(join(path,'build.json')))continue;
    const candidate=await readFailure(pub,path,t.P,t.M,id,signal);
    check(!selected || (selected.file===candidate.file && selected.line===candidate.line && selected.diagnostic===candidate.diagnostic),'Conflicting failed baseline attempts; operator reconciliation required');
    selected={pr:pub.pr,...t,evaluator:id,out:path,dir,...candidate};
  }
  if(!selected)return null;
  const prior=await previousDiagnostic(selected);
  if(prior)selected.priorDiagnostic=prior;
  await inherited(p,pub,t,selected,signal);
  const now=await pub.observed(signal);
  pub.checkBlock(now.pr,bind.block);
  check(now.H===t.H && now.M===t.M && isDeepStrictEqual(await pub.binding(),bind),'Publication binding changed during failure diagnosis; no recovery turn');
  return selected;
}
export async function beginRecovery(r:Recovery){
  await mkdir(dirname(r.dir),{recursive:true,mode:0o700});check(await realpath(dirname(r.dir))===dirname(r.dir),'Aliased recovery workspace');
  await mkdir(r.dir,{mode:0o700});const {source,...binding}=r;await atomicJson(join(r.dir,'request.json'),{...binding,sourceSha256:digest(source)});
}
