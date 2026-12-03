import { createHash } from 'node:crypto';
import { constants } from 'node:fs';
import { lstat, mkdtemp, open, readdir, realpath, rm } from 'node:fs/promises';
import { basename, dirname, join } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { branchRequest, certify, type BranchRequest, type CertifiedPair, type Request } from './certification.ts';
import { readBranchBasis, verifyBranchAttestation, type BranchBasis } from './branch-basis.ts';
import { CORPORA } from './evaluation.ts';
import type { Claim } from './claims.ts';
import { proofDiagnostic } from './recovery.ts';
import { promotedLedger } from './target-gate.ts';
import { atomicJson, branchName, check, digest, emptyBlock, oid, parts, Publisher, type Binding, type Parent } from './publication.ts';
import { current, evidenceBytes, ownedDirectory, requireBranchRecord, requireBranchTip, saveEvidence, StateConflict, type LocalResult, type Paths } from './state.ts';

const corpusPin = '91c60596fd6a43de189a1ccba8080a3b48797537';
const sha256 = (s: unknown): s is string => typeof s === 'string' && /^[0-9a-f]{64}$/.test(s);
const runDir = (p: Paths, n: number) => join(p.state, 'runs', String(n));
const journal = (p: Paths, n: number, name: 'request'|'intent'|'receipt') => join(runDir(p,n), 'publication', `${name}.json`);
const exists = (path: string) => lstat(path).then(() => true, (e: NodeJS.ErrnoException) => { if (e.code !== 'ENOENT') throw e; return false; });
const publicRef = (n: number, c: string) => `refs/pulse/public/${n}/${oid(c)}`;
const privateRef = (n: number) => `refs/pulse/private/${n}`;
const parentRef = (h: string, m: string) => `refs/pulse/parents/${oid(h)}/${oid(m)}`;
function reqDigest(r:Request) {
  const fields=[r.pr,r.iteration,r.H,r.M,r.P,r.privateCommit,r.tree,r.patchHash,r.itemId,r.beforeOut,r.beforeHash,r.afterHash,r.evaluator,...(r.pr===null?[r.branch]:[])];
  return digest(JSON.stringify(r.version===2 ? [2,...fields,r.kind,r.basisHash,r.afterOut,r.claims] : fields));
}

type Verify = typeof certify;
type TargetHashes = {beforeDiscoveryHash?:string;afterDiscoveryHash?:string;priorLedgerHash?:string;priorEvidenceHash?:string;promotedBound?:{pending:number;family:number}};
export type BranchPair = TargetHashes & {beforeOut:string;afterOut:string;tree:string;evaluator:string;beforeHash:string;afterHash:string};
type BranchFields = TargetHashes & {version:2;kind:BranchRequest['kind'];basisHash:string;pr:null;branch:typeof branchName};
export type Receipt = ({version:1;pr:number|null;branch?:typeof branchName} | BranchFields) & {
  url:string; iteration:number; privateParent:string; privateTree:string; privateCommit:string;
  publicParent:string; tree:string; publicCommit:string; expectedHead:string; upstream:string; checkedOfficial:string; checkedAt:string; movements:number;
  requestDigest:string; previousBlockDigest:string; blockDigest:string; evaluator:string; evidence:string; scope:string; corpus:string;
  beforeOut:string; afterOut:string; beforeHash:string; afterHash:string; claims:Claim[];
};
type Intent = Receipt & {parked?:true};

async function regular(path:string) {
  check(await realpath(path) === path, 'Unexpected symlink in private publication evidence');
  const fd = await open(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try { const s = await fd.stat(); check(s.isFile() && s.uid === process.getuid!() && s.nlink===1, 'Expected unaliased operator-owned publication evidence'); return fd; }
  catch (e) { await fd.close(); throw e; }
}
async function bytes(path:string) { const fd = await regular(path); try { return await fd.readFile(); } finally { await fd.close(); } }
const json = async <T>(path:string):Promise<T> => JSON.parse((await bytes(path)).toString());
const safePath = (path:string) => typeof path === 'string' && !/[\x00-\x1f\x7f\\]/.test(path) && path.split('/').every(s => s && s!=='.' && s!=='..');

// Record seals the inventories; a matching inventory alone is not evidence if its artifacts were removed or changed.
async function inventory(dir:string, expected:string, signal?:AbortSignal, red?:boolean) {
  const manifest = await bytes(join(dir,red ? 'failed-build.json' : 'evidence.json'));
  check(sha256(expected) && digest(manifest) === expected, 'Verification inventory digest mismatch');
  const table = JSON.parse(manifest.toString());
  check(table && typeof table==='object' && !Array.isArray(table) && Object.keys(table).length, 'Empty verification inventory');
  if(red!==undefined) {
    check(!(ownedDirectory(dir,true).mode & 0o077),'Nonprivate control evidence directory');
    const names = ['build.json','build.log','scope-ocaml.json','run_checker_regressions.py','evaluator.json'];
    if(red) {
      const {file}=proofDiagnostic((await bytes(join(dir,'build.log'))).toString(),name=>evidenceBytes(join(dir,'source','fstar',name)).toString());
      check(!(await readdir(dir)).some(n=>['complete.json','evidence.json','diagnostics.json'].includes(n) || CORPORA.some(c=>n===c.name || n.startsWith(`${c.name}.`))),'Failed control contains green evidence');
      names.push(`source/${file}`);
    } else {
      check(!await exists(join(dir,'failed-build.json')),'Successful control also contains a failed-build inventory');
      names.push('diagnostics.json','checker/checker','checker/native-tests','z3-install/bin/z3');
      for(const c of CORPORA) {
        names.push(`${c.name}.log`,`${c.name}.report.log`,`${c.name}.exit.json`,`${c.name}/selection.json`,`${c.name}/summary.json`,`${c.name}/results.jsonl`);
        if(c.manifest) names.push(`${c.name}/input-manifest.json`);
        for(let i=0;i<c.size;i++) {
          const stem=`${c.name}/logs/${String(i).padStart(6,'0')}`; names.push(`${stem}.stdout`,`${stem}.stderr`);
        }
      }
      const cache=join(dir,'fstar-cache'); ownedDirectory(cache,true);
      names.push(...(await readdir(cache)).filter(n=>n.endsWith('.checked')).map(n=>`fstar-cache/${n}`));
    }
    check(isDeepStrictEqual(Object.keys(table).sort(),names.sort()),'Incomplete or unexpected control inventory membership');
  }
  const buffer=Buffer.allocUnsafe(128*1024);
  for (const [name, hash] of Object.entries(table)) {
    signal?.throwIfAborted(); check(safePath(name) && sha256(hash), 'Invalid verification inventory row');
    const fd = await regular(join(dir,name)), h = createHash('sha256');
    try {
      for (;;) {
        signal?.throwIfAborted();
        const {bytesRead}=await fd.read(buffer,0,buffer.length,null);
        if(!bytesRead) break;
        h.update(buffer.subarray(0,bytesRead));
      }
    } finally { await fd.close(); }
    check(h.digest('hex') === hash, 'Retained verification artifact changed');
  }
}
export function checkControlInventory(out:string,hash:string,red:boolean,signal?:AbortSignal) { return inventory(out,hash,signal,red); }

function shape(r:Request, pub:Publisher, n:number, p:Paths) {
  check(r && r.pr === pub.pr && Number.isSafeInteger(n) && n>0 && r.iteration===n && r.itemId && typeof r.itemId==='string', 'Invalid publication request identity');
  check(r.branch===(pub.pr===null?branchName:undefined),'Wrong publication request destination');
  if(r.version===2) {
    check(pub.pr===null && sha256(r.basisHash) && (r.kind==='build-repair' ? r.itemId==='build-repair' : r.kind==='regression-target' && sha256(r.itemId)) && isDeepStrictEqual(r.claims,[]),'Invalid fork-only basis, item or claims');
  } else check(!['version','kind','basisHash','afterOut','claims'].some(k=>Object.hasOwn(r,k)),'Unsupported or downgraded publication request');
  for(const id of [r.H,r.M,r.P,r.privateCommit,r.tree]) oid(id);
  check([r.patchHash,r.evaluator,r.beforeHash,r.afterHash].every(sha256), 'Invalid publication evidence hashes');
  check(typeof r.beforeOut==='string' && dirname(r.beforeOut)===join(p.state,'baseline',r.P,r.evaluator) && /^attempt-[a-zA-Z0-9]+$/.test(basename(r.beforeOut)), 'Unbound baseline evidence directory');
}
function branchDecision(p:Paths,result:LocalResult) {
  check(result.commit && sha256(result.basisHash),'Missing sealed fork decision');
  const {basis,hash}=readBranchBasis(p,result.iteration,result.basisHash);
  check(result.kind===basis.kind,'Fork decision kind differs from its basis');
  requireBranchRecord(p,basis,hash,result);
  return {basis,request:branchRequest(basis,hash,result.commit)};
}
function accepted(p:Paths,r:Request,result:LocalResult) {
  check(result.iteration===r.iteration && result.base===r.P && result.item===r.itemId && result.ok===true && result.ciPass===true && result.accepted_change===1 && result.commit===r.privateCommit && result.patch===join(runDir(p,r.iteration),'attempt.patch'),'Not the accepted, green private result');
}
async function privateInputs(pub:Publisher,p:Paths,r:Request,signal?:AbortSignal,requestMissing=false) {
  const n = current(p); shape(r,pub,n,p);
  const run = runDir(p,n), result = await json<LocalResult>(join(run,'result.json'));
  if(requestMissing) check(!await exists(journal(p,n,'request')),'Conflicting fork request during restaging');
  else check(isDeepStrictEqual(await json(journal(p,n,'request')),r), 'Publication request differs from the recorded verification');
  accepted(p,r,result);
  const patch=await bytes(join(run,'attempt.patch'));
  check(patch.length && digest(patch)===r.patchHash && (await bytes(join(run,'attempt.sha256'))).toString()===`${r.patchHash}  attempt.patch\n`, 'Archived private patch changed');
  const git = (...args:string[]) => pub.text(args,p.worktree,signal);
  if(r.version===2) await requireBranchTip(p,r.privateCommit,signal);
  else check(await git('symbolic-ref','HEAD')==='refs/heads/loop/pulse-local' && await git('rev-parse','HEAD')===r.privateCommit && !await git('status','--porcelain=v1','--untracked-files=all'), 'Private accepted ref or checkout changed');
  check(await git('show','-s','--format=%P',r.privateCommit)===r.P && await git('rev-parse',`${r.privateCommit}^{tree}`)===r.tree && await pub.text(['rev-parse','--verify',parentRef(r.H,r.M)])===r.P, 'Private parent/tree not the verified pair');
  check(patch.equals(await pub.git(['diff','--binary','--full-index','--no-ext-diff','--no-textconv',r.P,r.privateCommit,'--'],p.worktree,undefined,signal)), 'Private commit differs from captured patch');
  if(r.version===2) {
    if(!requestMissing) check(!(ownedDirectory(join(run,'publication'),true).mode & 0o077),'Nonprivate fork publication directory');
    const {basis,request}=branchDecision(p,result);
    check(isDeepStrictEqual(request,r),'Request differs from the sealed fork decision');
    return {patch,basis};
  }
  check(!requestMissing && result.kind===undefined && result.basisHash===undefined && !await exists(join(run,'basis.json')),'Sealed fork decisions cannot use legacy requests');
  return {patch};
}
async function guard(pub:Publisher,p:Paths,r:Request,signal?:AbortSignal,requestMissing=false) {
  const {basis,patch}=await privateInputs(pub,p,r,signal,requestMissing);
  if(r.version===2) {
    check(basis,'No sealed fork basis');await originalEvidence(p,pub,r,basis,signal);
  } else {
    await inventory(r.beforeOut,r.beforeHash,signal);await inventory(join(runDir(p,r.iteration),'after'),r.afterHash,signal);
  }
  return patch;
}

function checkClaims(rows:Claim[], prior:Claim[]) {
  check(Array.isArray(rows),'Missing certified claim rows');
  const seen = new Map<string,Claim>();
  for (const c of rows) {
    check(c && safePath(c.path), 'Invalid certified claim path');
    if(c.kind==='formula') check(/^regressions\/(proofs|smtlib-sample)\/.+\.smt2$/.test(c.path) && c.name===c.path && sha256(c.sha256) && c.key===`${corpusPin}:${c.path}:${c.sha256}`, 'Invalid certified formula identity');
    else check(c.kind==='lemma' && c.path.startsWith('fstar/') && c.path.endsWith('.fst') && /^[\p{L}_][\p{L}\p{N}_']*(?:\.[\p{L}_][\p{L}\p{N}_']*)+$/u.test(c.name) && typeof c.type==='string' && c.type.trim() && Number.isSafeInteger(c.line) && c.line! > 0 && c.key===`${c.name}:${digest(c.type)}`, 'Invalid checked lemma identity');
    check(!seen.has(c.key),'Duplicate certificate claim key'); seen.set(c.key,c);
  }
  check(prior.every(c=>seen.get(c.key)?.kind===c.kind), 'Earlier public claim no longer certified');
}
const pathURL = (s:string) => s.split('/').map(p=>encodeURIComponent(p).replace(/[!'()*]/g,c=>`%${c.charCodeAt(0).toString(16).toUpperCase()}`)).join('/');
const code = (s:string) => { const fence='`'.repeat(1+Math.max(0,...Array.from(s.matchAll(/`+/g),m=>m[0].length))); return fence.length===1 ? `\`${s}\`` : `${fence} ${s} ${fence}`; };
const sorted = (claims:Claim[]) => [...claims].sort((a,b)=>a.kind<b.kind?-1:a.kind>b.kind?1:a.key<b.key?-1:a.key>b.key?1:0);
function block(pub:Publisher,c:string,claims:Claim[],previous:string) {
  if(pub.pr===null) {check(previous==='' && claims.length===0,'Branch-only publications cannot contain claim rows or a managed block');return '';}
  const links=`[PR #${pub.pr}](${pub.url}) · [verified update](${pub.commitUrl(c)})`;
  const rows=sorted(claims).map(q=>q.kind==='formula'
    ? `- The native checker certified the proof for ${code(q.path)}. [input](https://github.com/Z3Prover/z3test/blob/${corpusPin}/${pathURL(q.path)}) · ${links}`
    : `- F* checked ${code(q.name)} under its declared assumptions. [definition](https://github.com/elefthei/z3/blob/${c}/${pathURL(q.path)}#L${q.line}) · ${links}`);
  const text=rows.length?emptyBlock.replace('No formal claims published yet.',()=>rows.join('\n')):emptyBlock;
  return previous.includes('\r\n')?text.replaceAll('\n','\r\n'):text;
}
function bodyFor(body:string,previous:string,target:string,repair=false) {
  const {prefix,block:actual,suffix}=parts(body);
  check(actual===previous || (repair && actual===target), 'Published claims block was edited; refusing to overwrite it');
  const result=prefix+target+suffix;
  check(parts(result).block===target,'Claim text collides with managed block markers');
  check(result.length<=65_536 || [...result].length<=65_536,'Proposed PR body exceeds 65,536 characters');return result;
}
function message(x:Pick<Receipt,'pr'|'iteration'|'url'|'publicParent'|'tree'|'upstream'|'scope'|'corpus'|'evaluator'|'evidence'|'claims'> & ({version:1}|Pick<BranchFields,'version'|'kind'|'basisHash'>)) {
  const target=x.pr===null ? `Branch: ${x.url} refs/heads/${branchName}` : `PR: ${x.url}`;
  const outcome=x.version===1?'selected improvement verified; green candidate build and 242/242 cases evaluated'
    : `${x.kind==='build-repair'?'repaired inherited checker build':'selected native witness improved'}; 242 control cases attempted`;
  const text=[`Pulse: apply verified checker change (iteration ${x.iteration})`, '', target, `Parent: ${x.publicParent}`, `Tree: ${x.tree}`, `Official master: ${x.upstream}`, 'Verifier: F* v2026.10.25, full OCaml checker and native tests', `Evaluator SHA-256: ${x.evaluator}`, `Scope SHA-256: ${x.scope}`, `Corpus: Z3Prover/z3test@${x.corpus}; 17 proofs + 225 SMT-LIB sample cases`, `Outcome: ${outcome}`, `Evidence SHA-256: ${x.evidence}`];
  if(x.version===2) text.push(`Branch basis SHA-256: ${x.basisHash}`);
  if(x.pr!==null) {
    const rows=sorted(x.claims),rowHash=digest(JSON.stringify(rows.map(q=>q.kind==='formula'?[q.kind,q.key,q.path,q.sha256]:[q.kind,q.key,q.name,q.path,q.line,q.type])));
    text.push(`Certified rows SHA-256: ${rowHash}`,...rows.map(q=>q.kind==='formula'?`Certified formula: ${pathURL(q.path)} sha256:${q.sha256}`:`Checked F* lemma: ${q.name} type-sha256:${digest(q.type!)}`));
  }
  return text.join('\n');
}
async function pin(pub:Publisher,ref:string,commit:string,signal?:AbortSignal) {
  const old=await pub.text(['for-each-ref','--format=%(objectname)',ref],pub.repo,signal);
  if(old) check(old===commit,'Immutable publication ref changed');
  else await pub.git(['update-ref',ref,commit,''],pub.repo,undefined,signal);
}
const ledgerKeys=['priorLedgerHash','priorEvidenceHash'] as const;
const targetKeys=['beforeDiscoveryHash','afterDiscoveryHash',...ledgerKeys,'promotedBound'] as const;
const forkReceiptKeys='version kind basisHash pr branch iteration url privateParent privateTree privateCommit publicParent tree publicCommit expectedHead upstream checkedOfficial checkedAt movements requestDigest previousBlockDigest blockDigest evaluator evidence scope corpus beforeOut afterOut beforeHash afterHash claims'.split(' ');
function targetFields(kind:BranchRequest['kind'],data:TargetHashes):TargetHashes {
  if(kind==='build-repair') {
    check(['beforeDiscoveryHash','afterDiscoveryHash','promotedBound'].every(k=>!Object.hasOwn(data,k)),'Build repair cannot claim discovery evidence');
    if(ledgerKeys.every(k=>!Object.hasOwn(data,k)))return {};
    check(ledgerKeys.every(k=>sha256(data[k])),'Incomplete repair replay of previously promoted witnesses');
    return {priorLedgerHash:data.priorLedgerHash,priorEvidenceHash:data.priorEvidenceHash};
  }
  const {beforeDiscoveryHash,afterDiscoveryHash,priorLedgerHash,priorEvidenceHash,promotedBound:b}=data;
  check(kind==='regression-target' && [beforeDiscoveryHash,afterDiscoveryHash,priorLedgerHash,priorEvidenceHash].every(sha256) && b &&
    isDeepStrictEqual(Object.keys(b).sort(),['family','pending']) && Number.isSafeInteger(b.pending) && Number.isSafeInteger(b.family) && b.pending>=b.family && b.family>=0,'Incomplete fork witness evidence or pending bound');
  return {beforeDiscoveryHash,afterDiscoveryHash,priorLedgerHash,priorEvidenceHash,promotedBound:b};
}
async function verifyCommit(pub:Publisher,t:Receipt,signal?:AbortSignal) {
  check((t.version===1 || t.version===2) && t.pr===pub.pr && t.url===pub.url && Number.isSafeInteger(t.iteration) && t.iteration>0 && [0,1].includes(t.movements) && Number.isFinite(Date.parse(t.checkedAt)), 'Malformed publication journal');
  if(t.version===2) {
    check(t.pr===null && sha256(t.basisHash),'Invalid v2 fork journal');
    const extra=targetFields(t.kind,t);
    check(isDeepStrictEqual(Object.keys(t).sort(),[...forkReceiptKeys,...Object.keys(extra)].sort()),'Unexpected fork journal fields');
  } else check(!['kind','basisHash',...targetKeys].some(k=>Object.hasOwn(t,k)),'Downgraded fork journal');
  for(const id of [t.publicParent,t.tree,t.publicCommit,t.privateParent,t.privateTree,t.privateCommit,t.expectedHead,t.upstream,t.checkedOfficial]) oid(id);
  check(t.corpus===corpusPin && [t.requestDigest,t.previousBlockDigest,t.blockDigest,t.evaluator,t.evidence,t.scope,t.beforeHash,t.afterHash].every(sha256),'Invalid publication journal hashes');
  checkClaims(t.claims,[]);
  check(t.branch===(pub.pr===null?branchName:undefined) && (pub.pr!==null || (t.claims.length===0 && t.previousBlockDigest===digest('') && t.blockDigest===digest(''))),'Wrong journal destination or unexpected branch claim ledger');
  const proof=await pub.text(['show','-s','--format=%P%n%T%n%B',publicRef(t.iteration,t.publicCommit)],pub.repo,signal);
  check(proof===`${t.publicParent}\n${t.tree}\n${message(t)}` && await pub.text(['rev-parse','--verify',publicRef(t.iteration,t.publicCommit)])===t.publicCommit && await pub.text(['rev-parse','--verify',privateRef(t.iteration)])===t.privateCommit && await pub.text(['rev-parse','--verify',parentRef(t.expectedHead,t.upstream)])===t.publicParent, 'Publication journal does not match retained Git objects');
  check(await pub.text(['show','-s','--format=%P%n%T',t.privateCommit],pub.repo,signal)===`${t.privateParent}\n${t.privateTree}`,'Receipt private parent or tree differs from retained object');
}
async function originalEvidence(p:Paths,pub:Publisher,r:BranchRequest,basis:BranchBasis,signal?:AbortSignal) {
  const target=basis.kind==='regression-target'?{beforeDiscoveryHash:basis.beforeDiscoveryHash,afterDiscoveryHash:basis.afterDiscoveryHash,priorLedgerHash:basis.priorLedgerHash}:{};
  await verifyBranchAttestation(p,pub,r,{H:r.H,M:r.M,P:r.P},{beforeOut:r.beforeOut,afterOut:r.afterOut,beforeHash:r.beforeHash,afterHash:r.afterHash,tree:r.tree,evaluator:r.evaluator,...target},signal);
}
async function acknowledged(pub:Publisher,p:Paths,b:Binding,signal?:AbortSignal) {
  if(!b.iteration) {check(b.block.replaceAll('\r\n','\n')===(pub.pr===null?'':emptyBlock),'Bootstrap binding contains unacknowledged claims');return undefined;}
  const x=await json<Receipt>(journal(p,b.iteration,'receipt')); await verifyCommit(pub,x,signal);
  check(x.iteration===b.iteration && x.publicCommit===b.head && x.upstream===b.upstream && x.checkedOfficial===x.upstream && digest(b.block)===x.blockDigest && block(pub,x.publicCommit,x.claims,b.block)===b.block,'Acknowledged cursor differs from its receipt');
  if(x.version===2) {
    const r=await json<Request>(journal(p,x.iteration,'request')), result=await json<LocalResult>(join(runDir(p,x.iteration),'result.json'));
    shape(r,pub,x.iteration,p); accepted(p,r,result);
    const {basis,request}=branchDecision(p,result);
    check(r.version===2 && isDeepStrictEqual(r,request) && isDeepStrictEqual(await json(journal(p,x.iteration,'intent')),x),'Confirmed fork publication lost its basis or intent');
    if(x.beforeOut!==r.beforeOut) await originalEvidence(p,pub,r,basis,signal);
    await confirmBranchReceipt(pub,p,r,x,signal);
  }
  return x;
}
function bindOutputs(p:Paths,r:Request,parent:Parent,before:string,after:string) {
  const run=runDir(p,r.iteration);
  if(before===r.beforeOut && after===(r.version===2?r.afterOut:join(run,'after'))) {
    check(parent.P===r.P && parent.M===r.M,'Rebased evidence cannot reuse the original output pair');return;
  }
  const pair=dirname(before);
  check(typeof after==='string' && dirname(pair)===join(run,'publication') && /^pair-[a-zA-Z0-9]+$/.test(basename(pair)) && before===join(pair,'before') && after===join(pair,'after'), 'Verification output pair is outside this publication');
}
async function checkPair(pub:Publisher,p:Paths,r:BranchRequest,parent:Parent,pair:BranchPair,scope:string,evidence:string,signal?:AbortSignal) {
  bindOutputs(p,r,parent,pair.beforeOut,pair.afterOut);
  if(r.kind==='build-repair' && !pair.priorEvidenceHash) check(!promotedLedger(p,r.iteration-1).entries.length,'Repair skipped prior promoted witnesses');
  if(parent.P===r.P && parent.M===r.M) check(pair.evaluator===r.evaluator,'Original fork evaluator changed');
  if(pair.beforeOut===r.beforeOut) check(pair.beforeHash===r.beforeHash && pair.afterHash===r.afterHash && pair.tree===r.tree,'Original fork pair no longer matches request');
  check(scope===(await json<{scope_sha256:string}>(join(pair.afterOut,'build.json'))).scope_sha256,'Fork scope differs from the certified build');
  check(evidence===await verifyBranchAttestation(p,pub,r,parent,pair,signal),'Certified fork evidence no longer matches');
}
async function confirmBranchReceipt(pub:Publisher,p:Paths,r:BranchRequest,t:Receipt & {version:2},signal?:AbortSignal) {
  check(t.kind===r.kind && t.basisHash===r.basisHash && t.iteration===r.iteration && t.requestDigest===reqDigest(r) && t.expectedHead===r.H && t.privateCommit===r.privateCommit && t.privateParent===r.P && t.privateTree===r.tree && t.movements===Number(t.upstream!==r.M),'Fork receipt does not authorize this request');
  const parent={H:r.H,M:t.upstream,P:t.publicParent};
  await checkPair(pub,p,r,parent,t,t.scope,t.evidence,signal);
}
async function confirmIntent(pub:Publisher,p:Paths,b:Binding,r:Request,t:Intent,patch:Buffer,prior:Claim[],signal?:AbortSignal) {
  check(!t.parked && (t.checkedOfficial===t.upstream || t.movements===0),'Official master advanced again; publication is parked');
  await verifyCommit(pub,t,signal);
  check(t.iteration===r.iteration && t.requestDigest===reqDigest(r) && t.privateCommit===r.privateCommit && t.privateTree===r.tree && t.privateParent===r.P && t.expectedHead===r.H && b.head===r.H && b.iteration<r.iteration && t.previousBlockDigest===digest(b.block) && t.blockDigest===digest(block(pub,t.publicCommit,t.claims,b.block)) && t.movements===Number(t.upstream!==r.M),'Intent does not authorize this request and cursor');
  checkClaims(t.claims,prior);
  if(r.version===2) {
    check(t.version===2,'Cannot reconcile a v2 fork request using a legacy intent');
    check(await portedTree(pub,p,r,{H:r.H,M:t.upstream,P:t.publicParent},patch,signal)===t.tree,'Fork intent differs from the ported private patch');
    return confirmBranchReceipt(pub,p,r,t,signal);
  }
  check(t.version===1,'Legacy request cannot use a v2 fork intent');
  bindOutputs(p,r,{H:t.expectedHead,M:t.upstream,P:t.publicParent},t.beforeOut,t.afterOut);
  if(t.beforeOut!==r.beforeOut) {await inventory(t.beforeOut,t.beforeHash,signal); await inventory(t.afterOut,t.afterHash,signal);}
  else check(t.evaluator===r.evaluator && t.beforeHash===r.beforeHash && t.afterHash===r.afterHash,'Intent original evidence identity changed');
  check(t.evidence===digest(JSON.stringify({before:t.beforeHash,after:t.afterHash,claims:t.claims})), 'Intent certified evidence no longer matches');
}

// For a new parent there is no original tree OID to compare. Apply to a disposable index, not the publisher checkout.
async function portedTree(pub:Publisher,p:Paths,r:Request,parent:Parent,patch:Buffer,signal?:AbortSignal) {
  if(parent.P===r.P) return r.tree;
  const dir=await mkdtemp(join(runDir(p,r.iteration),'publication','index-'));
  try {
    await pub.git(['clone','-q','--shared','--no-checkout','--no-tags','--',pub.repo,dir],pub.repo,undefined,signal);
    await pub.git(['read-tree',parent.P],dir,undefined,signal); await pub.git(['apply','--cached','--binary','--whitespace=nowarn','-'],dir,patch,signal);
    return oid(await pub.text(['write-tree'],dir,signal));
  } finally { await rm(dir,{recursive:true,force:true}); }
}
async function finish(pub:Publisher,p:Paths,b:Binding,t:Receipt,signal?:AbortSignal) {
  const target=block(pub,t.publicCommit,t.claims,b.block), fresh=await pub.observed(signal);
  check(fresh.H===t.publicCommit,'Push not established at the bound fork ref');
  check(current(p)===t.iteration && isDeepStrictEqual(await pub.binding(),b),'Publication cursor changed before body reconciliation');
  if(pub.pr!==null) {
    const pr=await pub.pull(signal);check(pr.head.sha===t.publicCommit,'PR head changed before body update');
    const body=bodyFor(pr.body,b.block,target,true), editing=body!==pr.body;
    if(editing) {
      // A lost PATCH response says nothing about the resulting body. Only the following GET can acknowledge it.
      try { await pub.pull(signal,body); } catch { signal?.throwIfAborted(); }
    }
    const after=await pub.observed(signal);
    check(after.H===t.publicCommit && (!editing || after.pr?.body===body),'Public head or description not confirmed; intent retained');
    pub.checkBlock(after.pr,target);
  } else pub.checkBlock(fresh.pr,target);
  if(t.version===2) check(isDeepStrictEqual(await json(journal(p,t.iteration,'intent')),t),'Fork intent changed after observing public ref');
  const receiptPath=journal(p,t.iteration,'receipt');
  if(await exists(receiptPath)) check(isDeepStrictEqual(await json(receiptPath),t),'Conflicting existing publication receipt');
  else if(t.version===2) saveEvidence(receiptPath,JSON.stringify(t)+'\n',true);
  else await atomicJson(receiptPath,t);
  check(isDeepStrictEqual(await pub.binding(),b),'Publication cursor changed before acknowledgement');
  await atomicJson(pub.bindingFile,{...b,head:t.publicCommit,upstream:t.upstream,block:target,iteration:t.iteration} satisfies Binding);
  return t;
}
async function certifiedFields(pub:Publisher,p:Paths,r:Request,parent:Parent,v:CertifiedPair,signal?:AbortSignal) {
  const {beforeOut,afterOut}=v;
  if(r.version===2) {
    const b=v.branch;
    check(b && b.kind===r.kind && b.basisHash===r.basisHash && b.tree===v.tree && b.evaluator===v.evaluator && b.beforeOut===beforeOut && b.afterOut===afterOut && sha256(b.beforeHash) && sha256(b.afterHash),'Verifier returned a different fork decision or output pair');
    const {beforeHash,afterHash}=b, target=targetFields(b.kind,b);
    await checkPair(pub,p,r,parent,{beforeOut,afterOut,tree:v.tree,evaluator:v.evaluator,beforeHash,afterHash,...target},v.scope,v.evidence,signal);
    return {version:2,pr:null,branch:branchName,kind:r.kind,basisHash:r.basisHash,beforeHash,afterHash,...target} as const;
  }
  check(!v.branch,'Unexpected fork attestation for a legacy request');
  bindOutputs(p,r,parent,beforeOut,afterOut);
  const beforeHash=beforeOut===r.beforeOut?r.beforeHash:digest(await bytes(join(beforeOut,'evidence.json'))), afterHash=beforeOut===r.beforeOut?r.afterHash:digest(await bytes(join(afterOut,'evidence.json')));
  if(beforeOut!==r.beforeOut) {await inventory(beforeOut,beforeHash,signal);await inventory(afterOut,afterHash,signal);}
  else check(v.evaluator===r.evaluator,'Original evaluation was not run with this verifier');
  check(v.evidence===digest(JSON.stringify({before:beforeHash,after:afterHash,claims:v.claims})), 'Verifier receipt differs from paired inventories and claim rows');
  return {version:1,pr:r.pr,...(r.pr===null?{branch:branchName} as const:{}),beforeHash,afterHash} as const;
}
async function transact(pub:Publisher,p:Paths,r:Request,resuming:boolean,signal:AbortSignal|undefined,verify:Verify,activeLeader?:()=>boolean):Promise<Receipt> {
  signal?.throwIfAborted();check(pub.repo===p.repo && pub.state===p.state && (verify===certify || (pub.isFixture && r.version!==2)),'Unbound publisher or verifier');
  const leader=()=>check(r.version!==2 || resuming || activeLeader?.()===true,'Inactive Leader publication permit');
  leader();
  const b=await pub.binding(), patch=await guard(pub,p,r,signal), last=await acknowledged(pub,p,b,signal), prior=last?.claims??[];
  if(last && r.iteration===b.iteration) {
    check(last.requestDigest===reqDigest(r),'Wrong request for completed publication');const remote=await pub.observed(signal);
    check(remote.H===b.head,'Completed publication no longer matches fork ref');pub.checkBlock(remote.pr,b.block);return last;
  }
  check(r.iteration>b.iteration && r.H===b.head, 'Stale fork lease or publication iteration');
  const intentPath=journal(p,r.iteration,'intent');
  let previous:Intent|undefined=await exists(intentPath)?await json<Intent>(intentPath):undefined;
  if(r.version===2 && !previous) check(!await exists(join(dirname(intentPath),'leader-return.json')),'Leader checkpoint without a fork intent');
  check(!resuming || previous,'Missing Leader-authorized publication intent');
  if(previous) await confirmIntent(pub,p,b,r,previous,patch,prior,signal);
  const receiptPath=journal(p,r.iteration,'receipt');
  const recorded=await exists(receiptPath); if(recorded) check(previous && isDeepStrictEqual(await json(receiptPath),previous),'Receipt without matching authorized intent');
  const remote=await pub.observed(signal);
  if(previous && remote.H===previous.publicCommit) {
    check(previous.checkedOfficial===previous.upstream,'Observed head conflicts with publication checkpoint');
    if(recorded) pub.checkBlock(remote.pr,block(pub,previous.publicCommit,previous.claims,b.block));
    return finish(pub,p,b,previous,signal);
  }
  check(!recorded && remote.H===r.H,'Unacknowledged fork head changed');pub.checkBlock(remote.pr,b.block);
  await pub.git(['fetch','--no-tags','--no-recurse-submodules','--',p.worktree,r.privateCommit],pub.repo,undefined,signal);
  await pin(pub,privateRef(r.iteration),r.privateCommit,signal);
  let seen=previous?.checkedOfficial??r.M, movements=Number(seen!==r.M);
  // Retain each observed move across a crash; a second distinct move parks the same request.
  async function observeTrunk(m:string,at:string) {
    if(m===seen) return;
    if(previous) {
      previous.checkedOfficial=m;previous.checkedAt=at;
      if(movements) previous.parked=true;
      await atomicJson(intentPath,previous);
    }
    check(++movements<=1,'Official master advanced again during certification; publication parked');
    seen=m;
  }
  async function send(intent:Intent) {
    const final=await pub.observed(signal);check(final.H===r.H,'Fork lease changed before push');
    if(final.pr!==null) bodyFor(final.pr.body,b.block,block(pub,intent.publicCommit,intent.claims,b.block));else pub.checkBlock(final.pr,b.block);
    if(final.M!==intent.upstream) {await observeTrunk(final.M,final.checkedAt);return;}
    if(r.version===2) {
      check(current(p)===r.iteration && isDeepStrictEqual(await pub.binding(),b) && isDeepStrictEqual(await json(journal(p,r.iteration,'request')),r) && isDeepStrictEqual(await json(intentPath),intent),'Fork request, cursor or intended public effect changed');
      leader();
    }
    intent.checkedAt=final.checkedAt;await atomicJson(intentPath,intent);
    signal?.throwIfAborted();leader();
    // A transport error may arrive after Git accepted the push. Only the observed ref decides.
    try { await pub.push(intent.publicCommit,r.H,signal); } catch { signal?.throwIfAborted(); }
    return finish(pub,p,b,intent,signal);
  }
  await observeTrunk(remote.M,remote.checkedAt);
  for (;;) {
    const parent=await pub.parent(r.H,signal);
    const preparedAt=new Date().toISOString();await observeTrunk(parent.M,preparedAt);
    if(parent.M!==r.M) await pub.git(['merge-base','--is-ancestor',r.M,parent.M],pub.repo,undefined,signal);
    const expected=await portedTree(pub,p,r,parent,patch,signal);
    check(expected!==await pub.text(['rev-parse',`${parent.P}^{tree}`]),'Verified patch is empty on rebased parent');
    if(previous?.version===2 && previous.upstream===parent.M) {
      check(previous.publicParent===parent.P && previous.tree===expected,'Cannot resume this fork intent on a different parent or tree');
      const done=await send(previous);if(done)return done;continue;
    }
    const v=await verify(pub,p,r,parent,prior,signal);signal?.throwIfAborted();
    check(v.tree===expected && v.corpus===corpusPin && [v.evaluator,v.evidence,v.scope].every(sha256),'Verifier returned another tree or invalid attestation');
    checkClaims(v.claims,prior);
    check(pub.pr!==null || v.claims.length===0,'Branch-only verification cannot publish claim rows');
    const {beforeHash,afterHash,...destination}=await certifiedFields(pub,p,r,parent,v,signal);
    const info={...destination,url:pub.url,iteration:r.iteration,privateTree:r.tree,privateCommit:r.privateCommit,privateParent:r.P,publicParent:parent.P,tree:v.tree,expectedHead:r.H,upstream:parent.M,requestDigest:reqDigest(r),previousBlockDigest:digest(b.block),claims:v.claims,scope:v.scope,corpus:v.corpus,evaluator:v.evaluator,evidence:v.evidence,beforeOut:v.beforeOut,afterOut:v.afterOut,beforeHash,afterHash,movements};
    const text=message(info), C=previous && message(previous)===text ? previous.publicCommit : oid((await pub.git(['commit-tree',v.tree,'-p',parent.P],pub.repo,`${text}\n`,signal)).toString().trim());
    check(C!==r.privateCommit && await pub.text(['show','-s','--format=%P%n%T%n%B',C])===`${parent.P}\n${v.tree}\n${text}`,'Public commit does not match certified parent, tree and receipt');
    await pin(pub,publicRef(r.iteration,C),C,signal);
    if(r.version===2) {
      const {basis}=await privateInputs(pub,p,r,signal);check(basis,'Fork decision lost during certification');
      if(v.beforeOut!==r.beforeOut) await originalEvidence(p,pub,r,basis,signal);
    }
    check(current(p)===r.iteration && isDeepStrictEqual(await pub.binding(),b) && isDeepStrictEqual(await json(journal(p,r.iteration,'request')),r),'Publication authority changed during verification');
    const target=block(pub,C,v.claims,b.block);
    if(pub.pr!==null) {
      const pull=await pub.pull(signal);check(pull.head.sha===r.H,'Fork head changed before intent');bodyFor(pull.body,b.block,target);
    }
    const intent:Intent={...info,publicCommit:C,blockDigest:digest(target),checkedOfficial:parent.M,checkedAt:preparedAt};
    signal?.throwIfAborted();leader();
    if(r.version===2 && !previous) saveEvidence(intentPath,JSON.stringify(intent)+'\n',true);
    else await atomicJson(intentPath,intent);
    previous=intent;
    const done=await send(intent);if(done)return done;
  }
}
function fail(error:unknown):never {
  if(error instanceof StateConflict || (error instanceof Error && error.name==='AbortError')) throw error;
  throw new StateConflict('Publication evidence or operation could not be confirmed; private state preserved',{cause:error});
}
export async function publish(pub:Publisher,p:Paths,r:Request,signal?:AbortSignal,verify:Verify=certify,activeLeader?:()=>boolean):Promise<Receipt> {
  try {return await transact(pub,p,r,false,signal,verify,activeLeader);} catch(e){fail(e);}
}
export async function reconcile(pub:Publisher,p:Paths,signal?:AbortSignal,verify:Verify=certify):Promise<BranchRequest|undefined> {
  try {
    signal?.throwIfAborted();check(pub.repo===p.repo && pub.state===p.state && (verify===certify || pub.isFixture),'Unbound recovery publisher or verifier');
    const b=await pub.binding();await acknowledged(pub,p,b,signal);
    let n=0;
    if(!await exists(join(p.state,'iteration'))) check(!b.iteration && !(await readdir(p.state)).length,'Missing acknowledged campaign state');
    else n=current(p);
    check(n>=b.iteration,'Publication cursor ahead of private iteration');
    // Rejected/idle decisions need no receipts; no accepted private result may fall through this gap.
    for(let i=b.iteration+1;i<=n;i++) {
      const run=runDir(p,i);check(await realpath(run)===run,'Missing or foreign private iteration');
      check(!await exists(join(run,'.result.pending.json')) && !await exists(join(run,'.branch-import.pending.json')),'Interrupted private decision before publication');
      const decision=join(run,'result.json'), requested=await exists(journal(p,i,'request')), authorized=await exists(journal(p,i,'intent')), completed=await exists(journal(p,i,'receipt'));
      if(!await exists(decision)) {check(!requested && !authorized && !completed && !await exists(join(run,'attempt.patch')),'Unfinished private verification or publication');continue;}
      const result=await json<LocalResult>(decision);
      check(result.iteration===i && typeof result.ok==='boolean' && result.ok===(result.commit!==null) && result.accepted_change===Number(result.ok),'Invalid archived publication decision');
      if(!result.ok) {check(!requested && !authorized && !completed,'Publication journal on rejected or idle private result');continue;}
      if(result.kind && !authorized) {
        check(pub.pr===null && i===n && result.ciPass===true && !completed && !await exists(join(run,'publication','leader-return.json')),'Ambiguous unacknowledged fork decision');
        const {request}=branchDecision(p,result);check(request.H===b.head,'Stale fork decision');
        await guard(pub,p,request,signal,!requested);
        const remote=await pub.observed(signal);check(remote.H===b.head,'Fork moved without a retained intent');pub.checkBlock(remote.pr,b.block);
        return request; // A Leader can stage this decision; reconciliation itself cannot create an intent.
      }
      check(i===n && result.ciPass===true && requested && authorized,'Accepted private change lacks Leader authorization; preserve request and resume explicitly');
      await transact(pub,p,await json<Request>(journal(p,i,'request')),true,signal,verify);return;
    }
    const remote=await pub.observed(signal);check(remote.H===b.head,'Observed fork ref differs from acknowledged cursor');pub.checkBlock(remote.pr,b.block);
  } catch(e){fail(e);}
}
