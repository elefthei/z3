import { basename, dirname, join } from 'node:path';
import { lstatSync } from 'node:fs';
import { isDeepStrictEqual as same } from 'node:util';
import { analyze, evaluatorIdentity, forkPaths, prCandidateFailure, sh, validatePatch, type Analysis } from './evaluation.ts';
import { authenticateFailure, readFailure, type Recovery } from './recovery.ts';
import { checkParentHelperNames, checkProofBodies, pinnedProofParser } from './recovery-verify.ts';
import { checkRuleEdit, reviewedHooks } from './rule-edit.ts';
import { beforeScan, measureDiscovery, observedWitnesses, reopenDiscovery, rotation, seal, type Cohort,type Frozen,type Observation,type Witness } from './discovery.ts';
import { checkNativeImprovement, promotedBound, promotedFailure, promotedLedger, targetFailure, verifyPromoted } from './target-gate.ts';
import { check, digest, oid, type Parent, Publisher } from './publication.ts';
import { current, evidenceBytes, type Paths } from './state.ts';
import type { BranchRequest } from './certification.ts';
import { checkControlInventory, type BranchPair } from './transaction.ts';
import { readProposal } from './target.ts';

const hex=(s:unknown):s is string=>typeof s==='string' && /^[0-9a-f]{64}$/.test(s);
const hash=(p:string)=>digest(evidenceBytes(p));
const read=(p:string)=>JSON.parse(evidenceBytes(p).toString());
const exists=(p:string)=>lstatSync(p,{throwIfNoEntry:false})!==undefined;
const root=(p:Paths,n:number)=>join(p.state,'runs',String(n));
const parentOf=({H,M,P}:Parent):Parent=>({H,M,P});
const equalKeys=(v:object,k:string[])=>same(Object.keys(v).sort(),[...k].sort());
const common='iteration H M P evaluator beforeOut afterOut beforeHash afterHash patch patchHash tree k resultHash kind'.split(' ');
type Common=Parent & {iteration:number;evaluator:string;beforeOut:string;afterOut:string;beforeHash:string;afterHash:string;patch:string;patchHash:string;tree:string;k:number;resultHash:string};
export type BuildRepairBasis=Common & {kind:'build-repair';failedOut:string;verifiedAttempt:string;failedBuildHash:string;file:string;name:string;line:number;diagnostic:string};
export type RegressionTargetBasis=Common & {kind:'regression-target';id:string;hook:string;ordinal:number;cohort:Cohort;seed:string;inputSha256:string;checkIndex:number;unsatOrdinal:number;offerHash:string;selectionHash:string;beforeDiscoveryHash:string;afterDiscoveryHash:string;priorLedgerHash:string;discoveryVersion:string};
export type BranchBasis=BuildRepairBasis|RegressionTargetBasis;
export type BranchAssessment={basis:BranchBasis;basisHash:string;before:Analysis;after:Analysis};
const admitted=new WeakMap<BranchAssessment,string>();
function targetData(p:Paths,b:RegressionTargetBasis) {
  const dir=join(root(p,b.iteration),'discovery'),header=read(join(dir,'round.json')),selection=read(join(dir,'selection.json'));
  const f:Frozen={dir,header,selection,selectionHash:b.selectionHash}, offer=read(join(dir,'offer.json')),assignment=read(join(dir,'assignment.json'));
  const a=dirname(b.afterOut),grant=read(join(a,'request.json')),request=grant.binding,result=read(join(a,'result.json'));
  const {checksum,...value}=result,returned=read(join(dir,'generator-return.json')),admission=read(join(dir,'generator.json'));
  check(checksum===digest(JSON.stringify(value)) && grant.kind==='regression-target' && same(read(join(dir,'selection.seal.json')),{round:hash(join(dir,'round.json')),selection:b.selectionHash}) &&
    same(read(join(a,'capture.json')),{requestHash:result.requestHash,parent:b.P,tree:b.tree,patchHash:b.patchHash,files:result.files}) && result.authorReportHash===hash(join(a,'author-report.txt')) &&
    assignment.returnHash===hash(join(dir,'generator-return.json')) && admission.offerHash===b.offerHash && returned.offerHash===b.offerHash && returned.taskId===admission.task.taskId &&
    same(readProposal(returned.value,offer),{proposal:assignment.proposal}),'Target result, capture or settled proposal changed');
  const w:Witness|undefined=offer.offered.find((o:Witness)=>o.id===b.id);
  check(b.ordinal===header.ordinal && b.cohort===header.cohort && b.seed===header.seed && b.iteration===header.iteration && same(parentOf(header),parentOf(b)) &&
    header.evaluator===b.evaluator && header.discoveryVersion===b.discoveryVersion && offer.tree===header.tree && offer.discoveryVersion===b.discoveryVersion &&
    hash(join(dir,'selection.json'))===b.selectionHash && hash(join(dir,'offer.json'))===b.offerHash && offer.selectionHash===b.selectionHash &&
    hash(join(beforeScan(f),'inventory.json'))===b.beforeDiscoveryHash && offer.beforeHash===b.beforeDiscoveryHash &&
    hash(join(a,'discovery-after','inventory.json'))===b.afterDiscoveryHash && assignment.offerHash===b.offerHash && assignment.proposal.id===b.id && assignment.proposal.hook===b.hook &&
    assignment.task.taskId===request.taskId && grant.k===b.k && grant.assignmentHash===hash(join(dir,'assignment.json')) && request.targetId===b.id && request.hook===b.hook && request.offerHash===b.offerHash && request.selectionHash===b.selectionHash &&
    same(parentOf(request),parentOf(b)) && request.iteration===b.iteration && request.evaluator===b.evaluator && request.discoveryVersion===b.discoveryVersion &&
    w && w.inputSha256===b.inputSha256 && w.checkIndex===b.checkIndex && w.unsatOrdinal===b.unsatOrdinal && w.cohort===b.cohort &&
    result.status==='verified' && result.policyValid===true && result.k===b.k && result.afterOut===b.afterOut && result.parent===b.P && result.tree===b.tree &&
    result.patchHash===b.patchHash && result.requestHash===hash(join(a,'request.json')) && result.report?.priorLedgerHash===b.priorLedgerHash &&
    result.report?.priorEvidenceHash===hash(join(a,'prior-witnesses','inventory.json')),'Target basis, selection, grant or result changed');
  return {f,w,offer,assignment};
}
function validateBasis(p:Paths,n:number,b:BranchBasis) {
  const repair=b.kind==='build-repair';
  check((repair || b.kind==='regression-target') && equalKeys(b,[...common,...(repair?'failedOut verifiedAttempt failedBuildHash file name line diagnostic':'id hook ordinal cohort seed inputSha256 checkIndex unsatOrdinal offerHash selectionHash beforeDiscoveryHash afterDiscoveryHash priorLedgerHash discoveryVersion').split(' ')]) &&
    b.iteration===n && Number.isSafeInteger(n) && n>0 && Number.isSafeInteger(b.k) && b.k>0 && b.k<=99 && [b.H,b.M,b.P,b.tree].every(s=>typeof s==='string' && oid(s)) &&
    [b.evaluator,b.patchHash,b.beforeHash,b.afterHash,b.resultHash].every(hex) && dirname(b.beforeOut)===join(p.state,'baseline',b.P,b.evaluator) && /^attempt-[a-zA-Z0-9]+$/.test(basename(b.beforeOut)), 'Malformed branch basis');
  const d=dirname(b.afterOut);
  if(repair) check(dirname(d)===join(p.state,'proof-recovery',b.H,b.M,b.P,'direct-edit') && (basename(d)===b.evaluator || basename(d).startsWith(b.evaluator+'-') && hex(basename(d).slice(65))),'Repair path outside its reservation');
  else check(d===join(root(p,n),'attempts',String(b.k)),'Target path outside admitted attempt');
  check(basename(b.afterOut)==='after' && b.patch===join(d,'attempt.patch') && hash(b.patch)===b.patchHash && hash(join(d,'result.json'))===b.resultHash &&
    hash(join(b.beforeOut,repair?'failed-build.json':'evidence.json'))===b.beforeHash && hash(join(b.afterOut,'evidence.json'))===b.afterHash,'Wrong retained patch, control or attempt result');
  if(repair) {
    const request=read(join(d,'request.json')),result=read(join(d,'result.json'));
    check(b.failedOut===b.beforeOut && b.verifiedAttempt===d && b.failedBuildHash===hash(join(b.failedOut,'build.json')) && request.pr===null && result.pr===null &&
      request.out===b.beforeOut && request.dir===d && request.file===b.file && request.name===b.name && request.line===b.line && request.diagnostic===b.diagnostic &&
      request.evaluator===b.evaluator && same(parentOf(request),parentOf(b)) && result.out===b.afterOut && result.patch===b.patch && result.patchSha256===b.patchHash &&
      result.evaluator===b.evaluator && same(parentOf(result),parentOf(b)) && result.status==='verified' && result.ciPass===true && result.tested===242 && result.tree===b.tree && result.evidenceSha256===b.afterHash &&
      result.buildSha256===hash(join(b.afterOut,'build.json')),'Unbound recovery authority');
  } else {
    check([b.id,b.inputSha256,b.offerHash,b.selectionHash,b.beforeDiscoveryHash,b.afterDiscoveryHash,b.priorLedgerHash,b.discoveryVersion].every(hex) &&
      Number.isSafeInteger(b.ordinal) && b.ordinal>=0 && rotation[b.ordinal%6]===b.cohort,'Unbound regression attempt'); targetData(p,b);
  }
}
export function readBranchBasis(p:Paths,n:number,expectedHash?:string) {
  check(Number.isSafeInteger(n) && n>0,'Invalid branch basis iteration');
  const bytes=evidenceBytes(join(root(p,n),'basis.json')),hash=digest(bytes),basis:BranchBasis=JSON.parse(bytes.toString());
  check(expectedHash===undefined || expectedHash===hash,'Branch decision basis changed'); validateBasis(p,n,basis); return {basis,hash};
}
function freezeBasis(p:Paths,b:BranchBasis) {
  validateBasis(p,b.iteration,b); const path=join(root(p,b.iteration),'basis.json');
  if(exists(path)) check(same(read(path),b),'Prior decision has a different basis'); else seal(path,b); return b;
}
export function repairBasis(p:Paths,n:number,r:Recovery,k:number):BuildRepairBasis {
  const {H,M,P,evaluator,file,name,line,diagnostic}=r,afterOut=join(r.dir,'after'),resultPath=join(r.dir,'result.json'),v=read(resultPath);
  check(r.pr===null && current(p)===n && v.requestSha256===digest(JSON.stringify(r)),'Wrong recovery request identity');
  const b:BuildRepairBasis={kind:'build-repair',iteration:n,k,H,M,P,evaluator,file,name,line,diagnostic,beforeOut:r.out,failedOut:r.out,afterOut,verifiedAttempt:r.dir,failedBuildHash:hash(join(r.out,'build.json')),patch:v.patch,patchHash:v.patchSha256,tree:v.tree,beforeHash:hash(join(r.out,'failed-build.json')),afterHash:v.evidenceSha256,resultHash:hash(resultPath)};
  freezeBasis(p,b);return b;
}
function sameObligation(b:BuildRepairBasis,f:Pick<Recovery,'source'|'file'|'name'|'diagnostic'>) {
  const goal=(d:string)=>d.replace(/( at Z3\w+\.fst:)\d+;/,'$1;');
  const path=join(b.verifiedAttempt,'request.json'),raw=evidenceBytes(path),request=JSON.parse(raw.toString()),restored:Record<string,unknown>={};
  for(const [key,value] of Object.entries(request)){if(key==='sourceSha256')continue;if(key==='diagnostic')restored.source=f.source;restored[key]=value;}
  check(raw.toString()===JSON.stringify(request)+'\n' && digest(JSON.stringify(restored))===read(join(b.verifiedAttempt,'result.json')).requestSha256 &&
    f.file===b.file && f.name===b.name && goal(f.diagnostic)===goal(b.diagnostic) && digest(f.source)===request.sourceSha256,'Inherited proof obligation or recorded request changed');
}
export function regressionBasis(p:Paths,f:Frozen,w:Witness,hook:string,k:number,beforeOut:string):RegressionTargetBasis {
  const {iteration,H,M,P,evaluator,ordinal,cohort,seed,discoveryVersion}=f.header,dir=join(root(p,iteration),'attempts',String(k));
  check(current(p)===iteration,'Stale target iteration'); const r=read(join(dir,'result.json')),report=r.report;
  const b:RegressionTargetBasis={kind:'regression-target',iteration,k,H,M,P,evaluator,ordinal,cohort,seed,discoveryVersion,id:w.id,hook,inputSha256:w.inputSha256,checkIndex:w.checkIndex,unsatOrdinal:w.unsatOrdinal,offerHash:hash(join(f.dir,'offer.json')),selectionHash:f.selectionHash,
    beforeDiscoveryHash:report.beforeDiscoveryHash,afterDiscoveryHash:report.afterDiscoveryHash,priorLedgerHash:report.priorLedgerHash,beforeOut,afterOut:join(dir,'after'),patch:join(dir,'attempt.patch'),patchHash:r.patchHash,tree:r.tree,beforeHash:hash(join(beforeOut,'evidence.json')),afterHash:r.report.controlHash,resultHash:hash(join(dir,'result.json'))};
  freezeBasis(p,b);return b;
}

/** Validate the actual parent-to-index bytes; authority is never a verifier's textual assertion. */
export async function reviewBranchPatch(p:Paths,pub:Publisher,b:BranchBasis,t:Parent,right:Paths,signal?:AbortSignal) {
  const git=(...args:string[])=>pub.git(args,right.worktree,undefined,signal), text=async(...args:string[])=>(await git(...args)).toString().trimEnd();
  check(await text('rev-parse','HEAD')===t.P && !(await text('diff','--name-only','--')) && !(await text('ls-files','--others','--exclude-standard')),'Dirty or unbound branch verification checkout');
  const tree=oid(await text('write-tree')),manifest:{tests:string[];modules:string[]}=JSON.parse(await text('cat-file','blob',`${t.P}:fstar/tools/checker_modules.json`)),tests=new Set(manifest.tests.map(f=>'fstar/'+f));
  const changed=(await text('diff','--cached','--name-status','--no-renames',t.P,'--')).split('\n').map(s=>s.split('\t'));
  check(changed.every(([status,path])=>status==='M' && typeof path==='string' && /^fstar\/Z3\w+\.fst$/.test(path) && (tests.has(path)||manifest.modules.includes(basename(path)))),'Branch patch must modify only existing registered F* files');
  const names:string[]=[],checked=new Set<string>(),sources=[]; await pinnedProofParser(right);
  for(const [,path] of changed) {
    const file=path!;
    check((await text('ls-tree',t.P,'--',file)).startsWith('100644 blob ') && (await text('ls-tree',tree,'--',file)).startsWith('100644 blob '),'Changed native module mode');
    const before=(await git('cat-file','blob',`${t.P}:${file}`)).toString(),after=(await git('cat-file','blob',`${tree}:${file}`)).toString();
    sources.push({file,before,after}); if(b.kind==='build-repair') {names.push(...await checkProofBodies(right,file,before,after,signal,tests.has(file))); if(tests.has(file)) checked.add(file);}
  }
  if(b.kind==='build-repair') { check(sources.some(s=>s.file===b.file),'Repair did not modify the diagnosed proof module'); await checkParentHelperNames(p.repo,t.P,names,signal); }
  else {const hooks=await reviewedHooks(right,t.P,signal);check(hooks.some(h=>h.hook===b.hook),'Selected native hook contract changed'); await checkRuleEdit(right,t.P,b.hook,sources,signal);}
  const allowance=checked.size?{base:t.P,tree,files:checked}:undefined;
  await validatePatch(right,t.P,right.worktree,allowance);
  const bytes=await git('diff','--cached','--binary','--full-index','--no-renames','--no-ext-diff','--no-textconv',t.P,'--');
  if(t.P===b.P) check(tree===b.tree && bytes.equals(evidenceBytes(b.patch)),'Private assessment differs from originally captured patch');
  return {tree,allowance};
}

function checkReplay(p:Paths,dir:string,id:string,after:Pick<Analysis,'tree'|'evidenceSha256'>,n:number) {
  const ledger=promotedLedger(p,n-1),inventory=read(join(dir,'inventory.json'));
  check(hash(join(dir,'inventory.json'))===id && inventory.ledgerHash===ledger.digest && inventory.tree===after.tree && inventory.control===after.evidenceSha256 && inventory.results.length===ledger.entries.length,'Prior witness evidence changed');
  for(const [i,e] of ledger.entries.entries()) {
    const w=e.w,row=inventory.results[i],base=join(dir,digest(JSON.stringify([w.cohort,w.inputSha256,e.corpusCommit,e.manifestSha256]))),raw=read(join(base,'inventory.json'));
    check(row.id===w.id && row.iteration===e.iteration && row.failure===null && hash(join(base,'inventory.json'))===row.report && raw.control===after.evidenceSha256 &&
      raw.selection===hash(join(base,'selection.json')) && raw.run===hash(join(base,'run.log')) && (raw.diagnose===null || raw.diagnose===hash(join(base,'diagnose.log'))) && !promotedFailure(w,e.bound,raw.observation),'Promoted native bound changed');
    for(const [rel,sha] of Object.entries(raw.observation.artifacts)) { check(rel.split('/').every(v=>v && v!=='.' && v!=='..') && hash(join(base,'report',rel))===sha,'Prior witness log changed'); }
  }
  return ledger.digest;
}
function discoveryOutputs(p:Paths,b:RegressionTargetBasis,afterOut:string) {
  const {f}=targetData(p,b);return afterOut===b.afterOut?{before:beforeScan(f),after:join(dirname(b.afterOut),'discovery-after'),prior:join(dirname(b.afterOut),'prior-witnesses')}:
    {before:join(dirname(afterOut),'discovery-before'),after:join(dirname(afterOut),'discovery-after'),prior:join(dirname(afterOut),'prior-witnesses')};
}
/** Compute native paired grades. Original controls/observations are reopened; a new pair must use the same frozen inputs. */
export async function gradeBranch(p:Paths,pub:Publisher,b:BranchBasis,t:Parent,left:Paths,right:Paths,beforeOut:string,afterOut:string,create:boolean,signal?:AbortSignal) {
  const repair=b.kind==='build-repair', {tree}=await reviewBranchPatch(p,pub,b,t,right,signal);
  const before=await analyze(left,beforeOut,t.P,signal),after=await analyze(right,afterOut,t.P,signal),identity=await evaluatorIdentity(left,signal);
  check(before.sha===t.P && before.tree===await pub.text(['rev-parse',`${t.P}^{tree}`]) && before.evaluator===identity && after.sha===t.P && after.tree===tree && after.evaluator===identity &&
    hex(before.evidenceSha256) && hex(after.evidenceSha256) && prCandidateFailure(after)===null,'Wrong paired build or incomplete strict native control');
  const pair:BranchPair={beforeOut,afterOut,tree,evaluator:identity,beforeHash:before.evidenceSha256,afterHash:after.evidenceSha256};
  if(repair) {
    check(!before.buildOk && before.tested===0 && after.tested===242,'Not a failed-build to green-control repair');
    sameObligation(b,await authenticateFailure(left,pub,parentOf(t),beforeOut,signal));
    const ledger=promotedLedger(p,b.iteration-1);
    if(ledger.entries.length) {
      const dir=join(afterOut===b.afterOut?root(p,b.iteration):dirname(afterOut),'prior-repair-witnesses');
      if(!exists(dir)) { const prior=await verifyPromoted(p,ledger,afterOut,after,dir,undefined,undefined,signal);check(!prior.failure,prior.failure??'Repair regressed a promoted witness'); }
      pair.priorEvidenceHash=hash(join(dir,'inventory.json'));pair.priorLedgerHash=checkReplay(p,dir,pair.priorEvidenceHash,after,b.iteration);
    }
  } else {
    check(prCandidateFailure(before)===null,'Generated target lacks a green parent');
    const {w,f}=targetData(p,b),dirs=discoveryOutputs(p,b,afterOut),ledger=promotedLedger(p,b.iteration-1);
    check(ledger.digest===b.priorLedgerHash,'Promoted ledger changed');
    const get=(q:Paths,out:string,a:Analysis,d:string)=>create?measureDiscovery(q,f,out,a,d,undefined,undefined,signal):reopenDiscovery(q,f,out,a,d,sh,signal);
    const pre=await get(left,beforeOut,before,dirs.before),post=await get(right,afterOut,after,dirs.after),live=observedWitnesses(f.header.cohort,pre).get(w.id);
    check(live && (t.P!==b.P || same(live,w)),'Selected witness does not exist on certification parent');
    const reason=targetFailure(live,pre,post,before,after);check(!reason,reason??'Target not improved');
    if(create) { const prior=await verifyPromoted(p,ledger,afterOut,after,dirs.prior,undefined,undefined,signal); check(!prior.failure,prior.failure??'Prior witness regressed'); }
    const priorEvidenceHash=hash(join(dirs.prior,'inventory.json'));
    Object.assign(pair,{beforeDiscoveryHash:hash(join(dirs.before,'inventory.json')),afterDiscoveryHash:hash(join(dirs.after,'inventory.json')),priorLedgerHash:checkReplay(p,dirs.prior,priorEvidenceHash,after,b.iteration),priorEvidenceHash,promotedBound:promotedBound(w,post)});
  }
  if(beforeOut===b.beforeOut) check(pair.beforeHash===b.beforeHash && pair.afterHash===b.afterHash && pair.evaluator===b.evaluator && (repair || pair.beforeDiscoveryHash===b.beforeDiscoveryHash && pair.afterDiscoveryHash===b.afterDiscoveryHash),'Original typed evidence changed');
  return {before,after,pair};
}
export async function assessBranch(p:Paths,pub:Publisher,b:BranchBasis,left:Paths,right:Paths,signal?:AbortSignal):Promise<BranchAssessment> {
  const {basis,hash}=readBranchBasis(p,b.iteration);check(same(b,basis) && current(p)===b.iteration,'Private decision changed');
  const [l,r]=await Promise.all([forkPaths(left,pub,b),forkPaths(right,pub,b)]),{before,after}=await gradeBranch(p,pub,b,b,l,r,b.beforeOut,b.afterOut,false,signal);
  const a={basis,basisHash:hash,before,after};admitted.set(a,digest(JSON.stringify(a)));return a;
}
export function requireBranchAssessment(p:Paths,a:BranchAssessment) {
  check(admitted.get(a)===digest(JSON.stringify(a)) && current(p)===a.basis.iteration && same(a.basis,readBranchBasis(p,a.basis.iteration,a.basisHash).basis),'No current independent branch assessment');
}
export async function verifyBranchAttestation(p:Paths,pub:Publisher,r:BranchRequest,t:Parent,pair:BranchPair,signal?:AbortSignal) {
  const {basis:b}=readBranchBasis(p,r.iteration,r.basisHash),orig=pair.beforeOut===b.beforeOut,base=dirname(pair.beforeOut);
  check(pub.pr===null && r.kind===b.kind && t.H===b.H && (orig?same(parentOf(t),parentOf(b)) && pair.afterOut===b.afterOut && pair.tree===b.tree && pair.evaluator===b.evaluator && pair.beforeHash===b.beforeHash && pair.afterHash===b.afterHash:
    dirname(base)===join(root(p,b.iteration),'publication') && /^pair-[a-zA-Z0-9]+$/.test(basename(base)) && basename(pair.beforeOut)==='before' && pair.afterOut===join(base,'after')),'Wrong fork or unbound certification output');
  const repair=b.kind==='build-repair';
  await checkControlInventory(pair.beforeOut,pair.beforeHash,repair,signal); await checkControlInventory(pair.afterOut,pair.afterHash,false,signal);
  const beforeBuild=read(join(pair.beforeOut,'build.json')),afterBuild=read(join(pair.afterOut,'build.json'));
  check(beforeBuild.sha===t.P && afterBuild.sha===t.P && afterBuild.tree===pair.tree && beforeBuild.tree===await pub.text(['rev-parse',`${t.P}^{tree}`]) && beforeBuild.evaluator===pair.evaluator && afterBuild.evaluator===pair.evaluator && (repair?beforeBuild.exit_code>0:beforeBuild.exit_code===0) && afterBuild.exit_code===0,'Certified control build changed');
  let native:unknown=null;
  if(b.kind==='build-repair') {
    sameObligation(b,await readFailure(pub,pair.beforeOut,t.P,t.M,pair.evaluator,signal));
    const ledger=promotedLedger(p,b.iteration-1);
    if(ledger.entries.length) {
      const dir=join(orig?root(p,b.iteration):base,'prior-repair-witnesses'),prior=hash(join(dir,'inventory.json'));
      check((orig && pair.priorLedgerHash===undefined && pair.priorEvidenceHash===undefined || pair.priorLedgerHash===ledger.digest && pair.priorEvidenceHash===prior) &&
        checkReplay(p,dir,prior,{tree:pair.tree,evidenceSha256:pair.afterHash},b.iteration)===ledger.digest,'Repair failed prior promoted regressions');
      native={prior,ledger:ledger.digest};
    } else check(pair.priorLedgerHash===undefined && pair.priorEvidenceHash===undefined,'Spurious repair witness ledger');
  }
  if(b.kind==='regression-target') {
    const {f,w}=targetData(p,b),dirs=discoveryOutputs(p,b,pair.afterOut),pre=hash(join(dirs.before,'inventory.json')),post=hash(join(dirs.after,'inventory.json'));
    const load=(dir:string,build:typeof afterBuild,control:string)=>{
      const native=read(join(dir,'inventory.json'));
      check(native.tree===build.tree && native.evaluator===pair.evaluator && native.control===control && native.selectionHash===f.selectionHash && native.discoveryVersion===f.header.discoveryVersion && native.sourceSha===build.source_sha && native.checkerSha256===build.checker_sha256 && native.complete && native.attempted===f.selection.cases.length,'Wrong paired native inventory');
      for(const [rel,sha] of Object.entries(native.artifacts))check(rel.split('/').every(s=>s && s!=='.' && s!=='..') && hash(join(dir,'report',rel))===sha,'Raw discovery report changed');
      for(const [rel,sha] of Object.entries(native.logs))check(['run.log','diagnose.log'].includes(rel) && hash(join(dir,rel))===sha,'Raw discovery command log changed');
      return native as Observation;
    };
    check(pre===pair.beforeDiscoveryHash && post===pair.afterDiscoveryHash,'Discovery attestation changed');
    for(const c of f.selection.cases) check(hash(join(f.selection.root,c.path))===c.sha256,'Frozen input bytes changed after certification');
    if(f.selection.manifest) check(hash(f.selection.manifest)===f.selection.manifestSha256,'Frozen discovery manifest changed');
    const preObs=load(dirs.before,beforeBuild,pair.beforeHash),postObs=load(dirs.after,afterBuild,pair.afterHash);
    const live=observedWitnesses(f.header.cohort,preObs).get(w.id);check(live,'Selected target disappeared');checkNativeImprovement(live,preObs,postObs);
    const bound=promotedBound(w,postObs),prior=hash(join(dirs.prior,'inventory.json'));
    const ledger=promotedLedger(p,b.iteration-1);
    check(ledger.digest===b.priorLedgerHash && pair.priorLedgerHash===ledger.digest && (orig && pair.priorEvidenceHash===undefined || pair.priorEvidenceHash===prior) && (orig && pair.promotedBound===undefined || same(pair.promotedBound,bound)),'Changed prior evidence or promoted bound');
    check(checkReplay(p,dirs.prior,prior,{tree:pair.tree,evidenceSha256:pair.afterHash},b.iteration)===ledger.digest,'Prior replay does not match ledger');
    native={pre,post,prior,ledger:ledger.digest,bound};
  }
  return digest(JSON.stringify({version:2,kind:b.kind,basis:r.basisHash,H:t.H,M:t.M,P:t.P,tree:pair.tree,evaluator:pair.evaluator,beforeOut:pair.beforeOut,afterOut:pair.afterOut,before:pair.beforeHash,after:pair.afterHash,native,claims:[]}));
}
