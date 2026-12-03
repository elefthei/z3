import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { closeSync, lstatSync, mkdirSync, openSync, readdirSync, rmdirSync, unlinkSync, writeFileSync } from 'node:fs';
import { basename, dirname, join, resolve } from 'node:path';
import { isDeepStrictEqual as same } from 'node:util';
import { check, digest, oid } from './publication.ts';
import { evidenceBytes, ownedDirectory } from './state.ts';

// One retained authority, never the newest result found on disk.
const historical = {
  result: 'b50e2d9877908329873cbbbb08f6aff5ead1b8ddf2fae4dca6c78b149d7ab88b',
  request: '75102ed0c64c6069dc3119c542545f66d5b6a0df38b02604c4d74bf8a763b50b',
  patch: '7ef60a9c32c45af279efb87cfc545508d5bcb19bd23f00e459e8ed077818c750',
  inventory: '349828692d5428d05e718e127c688cb0660190a3689ae3d4c55b1637fec444bb',
};
export const reproducedPins = Object.freeze({
  resultHash: 'ab718cc69bfc2daaa5de689c21d30599290bc9ad015e8056db05cd493b7f9b0b',
  logHash: 'aaf18138b4bcc5c977a90a34594c66bcbd27c2e73b5ab16e4a563d6f43c1f7fe',
  solverHash: 'd3f52be204f6e40c7a3f3c6e56aa161d52abc1f3c95cff673a4024bfba5ebb19',
});
type Reproduction = {out:string; resultHash:string; logHash:string; solverHash:string; beforeSolverHash:string};
type TestedRepair = {P:string; M:string; H:string; tree:string; files:Record<string,{originalSha256:string;candidateSha256:string}>};
type SourceInputs = {parentManifest:string; parentBuild:string; upstreamScope:string; harnessBlob:string; fstar:string; harnessSha256:string};
const env = {PATH:'/usr/bin:/bin', LC_ALL:'C', HOME:'/nonexistent', GIT_CONFIG_NOSYSTEM:'1', GIT_CONFIG_GLOBAL:'/dev/null',
  GIT_OPTIONAL_LOCKS:'0', GIT_NO_REPLACE_OBJECTS:'1', GIT_ALLOW_PROTOCOL:'', GIT_TERMINAL_PROMPT:'0'};
const hex = (s:unknown):s is string => typeof s === 'string' && /^[a-f0-9]{64}$/.test(s);
function pinned(path:string, sha:string) {
  const b = evidenceBytes(path);
  check(hex(sha) && digest(b) === sha, `Cache provenance digest mismatch: ${path}`);
  return b;
}
const json = (path:string) => JSON.parse(evidenceBytes(path).toString());
const privateDirectory = (p:string) => check(!(ownedDirectory(p,true).mode & 0o077), `Not a private cache fixture directory: ${p}`);
const fixture = (root:string) => {
  check(dirname(root) === '/btrfs/junco-test-tmp' && /^native-fork\.[A-Za-z0-9]+$/.test(basename(root)), 'Cache reproduction is restricted to the offline native fixture');
  privateDirectory(root);
};

// Check the disk bytes, not an index stat or a caller's assertion that a checkout is clean.
function source(out:string, head:string, tree:string, parent:string, edits:string[], id:SourceInputs) {
  const root = join(out,'source');
  privateDirectory(root); ownedDirectory(join(root,'.git'),true);
  const git = (...args:string[]) => execFileSync('/usr/bin/git',['-c','core.hooksPath=/dev/null','-c','core.fsmonitor=false',...args],{cwd:root,env,encoding:'utf8'});
  const headers = ['checker_modules.json','build_ocaml_checker.ps1','checker_scope.py','run_checker_regressions.py'];
  check(git('rev-parse','--show-toplevel','--absolute-git-dir','HEAD','HEAD^{tree}',...headers.map(n=>`HEAD:fstar/tools/${n}`)).trimEnd() ===
    [root,join(root,'.git'),oid(head),oid(tree),id.parentManifest,id.parentBuild,id.upstreamScope,id.harnessBlob].join('\n') &&
    (head === parent || git('rev-parse','HEAD^').trimEnd() === parent), 'Wrong source commit, tree, parent or native build headers');
  git('fsck','--strict','--no-reflogs','--no-dangling','--no-progress',head);
  const changes = git('diff','--no-renames','--no-ext-diff','--name-only','-z',parent,tree,'--').split('\0').filter(Boolean);
  check(same(changes.sort(),[...edits].sort()) && !git('ls-files','--others','--exclude-standard','-z'), 'Unexpected native build source changes');
  for (const row of git('ls-tree','-rz',tree).split('\0').filter(Boolean)) {
    const m = /^(100644|100755) blob ([a-f0-9]{40})\t([^\x00-\x1f]+)$/.exec(row);
    check(m && m[3].split('/').every(n=>n && n!=='.' && n!=='..'), 'Unsupported native source entry');
    const path = join(root,m[3]), b = evidenceBytes(path);
    check(createHash('sha1').update(`blob ${b.length}\0`).update(b).digest('hex') === m[2] &&
      Boolean(lstatSync(path).mode & 0o100) === (m[1] === '100755'), `Retained native source changed: ${m[3]}`);
  }
  const {modules,tests} = json(join(root,'fstar/tools/checker_modules.json'));
  const names:string[] = [...modules,...tests];
  const scope = json(join(out,'scope-ocaml.json'));
  check(new Set(names).size === names.length && names.every(n=>/^Z3\w+\.fsti?$/.test(n)) && scope.source_sha === head && scope.fstar === id.fstar.trim() &&
    scope.mode === 'full' && scope.backend === 'ocaml' && scope.native_tests === true && scope.selected_count === names.length &&
    same(scope.selected_modules,names) && same(scope.registered_not_selected,[]), 'Incomplete or mismatched native module scope');
  pinned(join(out,'run_checker_regressions.py'),id.harnessSha256);
  return names;
}

function solver(out:string, sha:string, head:string, log:string) {
  const path = join(out,'z3-install/bin/z3');
  pinned(path,sha); pinned(join(out,'z3-build/z3'),sha);
  const version = execFileSync(path,['-version'],{cwd:out,env,encoding:'utf8',timeout:10000}).trimEnd();
  const rows = log.split(/\r?\n/).filter(s=>s.startsWith('Installed F*/Pulse SMT solver: '));
  check(version === `Z3 version 5.4.2 - 64 bit - build hashcode ${head}` && same(rows,[`Installed F*/Pulse SMT solver: ${path} (${version})`]),
    'Installed solver version or source differs from its strict build log');
  const cache = evidenceBytes(join(out,'z3-build/CMakeCache.txt')).toString().split(/\r?\n/).filter(s=>s && !s.startsWith('//') && !s.startsWith('#'));
  check(cache.includes(`CMAKE_HOME_DIRECTORY:INTERNAL=${join(out,'source')}`) && cache.includes(`CMAKE_INSTALL_PREFIX:PATH=${join(out,'z3-install')}`),
    'Solver was not built from the evaluated checkout into this output');
  return cache.map(s=>s.replaceAll(out,'$OUT'));
}

function reproducedModules(r:Reproduction, old:TestedRepair, current:SourceInputs, names:string[], inventory:Record<string,string>, recipe:string[]) {
  const {out,resultHash,logHash,solverHash} = r;
  check(same({resultHash,logHash,solverHash},reproducedPins), 'Wrong independent reproduction pins');
  privateDirectory(out);
  const dir = dirname(out), rejected = JSON.parse(pinned(join(dir,'result.json'),resultHash).toString());
  check(rejected.out === out && out === join(dir,'after') && rejected.patch === join(dir,'attempt.patch') && rejected.status === 'rejected' && rejected.tested === 0 && !rejected.ciPass &&
    rejected.reason === 'F* checkpoint timed out after 120 minutes while verifying Z3SortedIntDivisionTests.fst' &&
    rejected.pr === null && rejected.P === old.P && rejected.M === old.M && rejected.H === old.H && rejected.tree === old.tree &&
    same(rejected.files,old.files) && rejected.patchSha256 === historical.patch && rejected.evaluator === digest(JSON.stringify(current)) &&
    same(json(join(out,'evaluator.json')), current) && !['build.json','evidence.json','complete.json'].some(n=>lstatSync(join(out,n),{throwIfNoEntry:false})), 'Not the bound independent, incomplete checkpoint');
  fixture(out.slice(0,out.indexOf('/Z3-pulse-loop-fstar-proofs-junco/')));
  pinned(rejected.patch,historical.patch); pinned(join(out,'source.patch'),historical.patch);
  const head = oid(json(join(out,'scope-ocaml.json')).source_sha);
  check(same(source(out,head,rejected.tree,rejected.P,Object.keys(rejected.files),current),names), 'Reproduction selected different sources');
  const log = pinned(join(out,'build.log'),logHash).toString();
  check(same(solver(out,solverHash,head,log),recipe), 'Reproducing solver build recipe differs');
  const sections = log.split(/^Verifying (Z3\w+\.fsti?)\r?\n/gm).slice(1);
  const completed = new Set<string>(), fresh = new Set<string>();
  check(sections.length === 2*140 && sections[278] === 'Z3SortedIntDivisionTests.fst', 'Incomplete checkpoint log membership');
  for (let i=0;i<sections.length;i+=2) {
    const name=sections[i], lines=sections[i+1].split(/\r?\n/), done=i+2<sections.length;
    check(name===names[i/2] && lines.filter(s=>s==='All verification conditions discharged successfully').length === Number(done), 'Ambiguous completed F* section');
    if (!done) continue;
    const file = `${name}.checked`;
    completed.add(file); pinned(join(out,'fstar-cache',file),inventory[`fstar-cache/${file}`]);
    // The failed parent's cached prefix also printed success. Require actual declaration type checking here.
    if (lines.some(s=>s.startsWith(name.split('.')[0]+'.') && s.includes(', profiled FStarC.TypeChecker.Tc.process_one_decl:'))) fresh.add(name);
  }
  check(same(readdirSync(join(out,'fstar-cache')).sort(),[...completed].sort()) && fresh.size === 84, 'Incomplete or unexpected independently reproduced cache');
  return fresh;
}

/** Host-only offline projection. `changed` comes from the independently checked candidate diff against the historical tree. */
export function seedHistoricalCache(oldResult:string,beforeOut:string,dest:string,changed:string[],reproduced?:Reproduction):void {
  const dir = dirname(oldResult), after = join(dir,'after'), destParent = dirname(dest);
  privateDirectory(dir); privateDirectory(after); privateDirectory(beforeOut); privateDirectory(destParent);
  check(dest === resolve(dest) && !lstatSync(dest,{throwIfNoEntry:false}), 'Cache destination exists or is not canonical');
  const old = JSON.parse(pinned(oldResult,historical.result).toString()), request = JSON.parse(pinned(join(dir,'request.json'),historical.request).toString());
  const inventory:Record<string,string> = JSON.parse(pinned(join(after,'evidence.json'),historical.inventory).toString());
  check(oldResult === join(request.dir,'result.json') && old.out === after && old.pr === null && old.status === 'verified' && old.tested === 242 && old.ciPass &&
    old.patch === join(dir,'attempt.patch') && old.patchSha256 === historical.patch && old.evidenceSha256 === historical.inventory && old.buildSha256 === inventory['build.json'] &&
    ['H','M','P','pr','file','line','name','sourceSha256','evaluator'].every(k=>old[k] === request[k]) && request.out === old.failedOut, 'Historical cache reservation identity mismatch');
  fixture(destParent);
  check(beforeOut.startsWith(destParent+'/') && dest!==beforeOut && !beforeOut.startsWith(dest+'/'), 'Destination and control are not distinct fixtures of the same offline run');
  pinned(old.patch,historical.patch); pinned(join(after,'source.patch'),historical.patch);
  const build = JSON.parse(pinned(join(after,'build.json'),old.buildSha256).toString());
  const id = JSON.parse(pinned(join(after,'evaluator.json'),inventory['evaluator.json']).toString());
  const oldLog = pinned(join(after,'build.log'),build.build_log_sha256).toString();
  check(build.evaluator === old.evaluator && digest(JSON.stringify(id)) === old.evaluator && build.sha === old.P && build.tree === old.tree && build.exit_code === 0 &&
    id.parent === old.P && id.upstream === old.M && id.fstarCheckpointTimeoutMs === 7200000 && build.scope_sha256 === inventory['scope-ocaml.json'] &&
    build.z3_sha256 === inventory['z3-install/bin/z3'] && build.build_log_sha256 === inventory['build.log'], 'Historical compiler build provenance mismatch');
  pinned(join(after,'scope-ocaml.json'),build.scope_sha256);
  const now = json(join(beforeOut,'evaluator.json')), before = json(join(beforeOut,'build.json'));
  const {evaluationSha256:oldPolicy,...oldInputs} = id;
  const {evaluationSha256,rulePolicySha256,proofPolicySha256,failurePolicySha256,...inputs} = now;
  check(hex(oldPolicy) && same(oldInputs,inputs) && before.evaluator === digest(JSON.stringify(now)) && before.sha === old.P && before.source_sha === old.P &&
    before.fstar_exe === build.fstar_exe, 'Current toolchain, source or evaluator inputs differ from historical verification');
  for (const [file,hash] of Object.entries({ 'evaluation.ts':evaluationSha256,'rule-edit.ts':rulePolicySha256,'recovery-verify.ts':proofPolicySha256,'recovery.ts':failurePolicySha256 }))
    pinned(join(import.meta.dir,file),hash as string);
  pinned(before.fstar_exe,id.fstarSha256);
  const oldNames = source(after,build.source_sha,old.tree,old.P,Object.keys(old.files),id);
  const names = source(beforeOut,before.source_sha,before.tree,old.P,[],now);
  check(same(names,oldNames) && changed.length > 0 && new Set(changed).size === changed.length && changed.every(n=>names.some(m=>n===`fstar/${m}`)), 'Wrong registered sources or changed-file exclusion');
  const recipe = solver(after,build.z3_sha256,build.source_sha,oldLog);
  const beforeLog = pinned(join(beforeOut,'build.log'),before.build_log_sha256).toString();
  if (reproduced) check(!reproduced.out.startsWith(destParent+'/'), 'Do not write a cache projection into the retained reproduction fixture');
  const beforeSolver = reproduced ? reproduced.beforeSolverHash : build.z3_sha256;
  check(hex(beforeSolver) && (before.z3_sha256===undefined || before.z3_sha256===beforeSolver), 'Missing or mismatched control solver digest');
  check(same(solver(beforeOut,beforeSolver,before.source_sha,beforeLog),recipe), 'Current solver build recipe differs');
  const allowed = reproduced ? reproducedModules(reproduced,old,now,names,inventory,recipe) : new Set(names);
  const cache = join(after,'fstar-cache'), entries = names.map(n=>n+'.checked').sort();
  privateDirectory(cache);
  check(same(readdirSync(cache).sort(),entries) && same(Object.keys(inventory).filter(k=>k.startsWith('fstar-cache/')).sort(),entries.map(k=>'fstar-cache/'+k)), 'Incomplete or unregistered historical cache');
  mkdirSync(dest,{mode:0o700});
  const written:string[]=[];
  try {
    for (const name of names) {
      const artifact = name+'.checked', b = pinned(join(cache,artifact),inventory['fstar-cache/'+artifact]);
      if (!allowed.has(name) || changed.includes('fstar/'+name)) continue;
      const out = join(dest,artifact), fd = openSync(out,'wx',0o600);
      written.push(out);
      try { writeFileSync(fd,b); } finally { closeSync(fd); }
    }
  } catch (e) { for (const path of written) unlinkSync(path); rmdirSync(dest); throw e; }
}
