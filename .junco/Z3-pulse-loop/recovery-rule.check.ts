import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { basename, dirname, join } from 'node:path';
import { checkRuleEdit, reviewedHooks, reviewedHooksAt, RULE_REFERENCE as M } from './rule-edit.ts';
import { paths } from './state.ts';

// The environment selects a read-only object store *only for this offline fixture*.
// A substituted repository cannot supply a different source tree for the reviewed OID.
export async function checkRecoveryRule(tc:{exe:string;z3:string;version:string}) {
  const dir=await mkdtemp(join(process.env.PULSE_CHECK_TMPDIR??tmpdir(),'pulse-rule-policy-'));
  const repo=join(dir,'fixture'),fs=join(repo,'fstar'),cache=join(dir,'cache'),p={...paths(),repo,worktree:repo,fstarExe:tc.exe};
  const git=(cwd:string,...args:string[])=>execFileSync('/usr/bin/git',['-c','core.hooksPath=/dev/null','-c','protocol.allow=never','-c','protocol.file.allow=always',...args],{cwd,encoding:'utf8',env:{PATH:'/usr/bin:/bin',GIT_CONFIG_NOSYSTEM:'1',GIT_CONFIG_GLOBAL:'/dev/null',GIT_NO_REPLACE_OBJECTS:'1',GIT_NO_LAZY_FETCH:'1'}});
  try {
    const source=process.env.PULSE_RULE_FIXTURE_REPO??join(import.meta.dir,'..','..');
    git(dir,'clone','-q','--no-checkout','--shared','--',source,repo);
    git(repo,'read-tree',M);git(repo,'restore',`--source=${M}`,'--worktree','--',':(top,glob)fstar/*.fst',':(top,glob)fstar/*.fsti','fstar/tools/checker_modules.json');
    const hooks=await reviewedHooks(p,M);
    assert.equal(hooks.length,7);
    // A changed proof body must not disable unrelated checker hooks at the next parent.
    const dep='fstar/Z3BvExtract.fst',parent=await readFile(join(repo,dep),'utf8');
    const body='= assert_norm (pow2 0 == 1);\n    lemma_shift_concat wy l x y;';
    assert.ok(parent.includes(body));
    await writeFile(join(repo,dep),parent.replace(body,'= assert (wx > 0);\n    '+body.slice(2)));
    git(repo,'add','--',dep);
    const repaired=git(repo,'write-tree').trim();
    assert.deepEqual((await reviewedHooks(p,repaired)).map(h=>h.hook),hooks.map(h=>h.hook));
    git(repo,'restore',`--source=${M}`,'--staged','--worktree','--',dep);
    for(const h of hooks){assert.ok(h.callers.length>=2);assert.match(h.contract,/\brequires\b/);assert.match(h.contract,/\bensures\b/);}
    const h=hooks.find(h=>h.hook==='Z3FiniteFieldLemma.equivalent')!,f=h.module,t=h.tests[0]!;
    const src=await readFile(join(repo,f),'utf8'),tests=await readFile(join(repo,t),'utf8'),helper='pulse_fixture_reflexive',lemma='pulse_fixture_reflexive_sound';
    const add=`private let ${helper} (a b:expr) : bool = a = b\n\nprivate let ${lemma} (a b:expr) : Lemma (requires ${helper} a b) (ensures a == b) = ()\n\n`;
    const success=`((${h.success}) || (${helper} a b))`;
    const candidate=src.replace(h.signature,add+h.signature).replace(h.success,success)
      .replace(h.contract,h.contract+` if ${helper} a b then ${lemma} a b else\n   `);
    const pos=`${h.hook} true_expr true_expr`,neg=`not (${h.hook} true_expr false_expr)`;
    const ct=(n:string,prop:string)=>`\nlet pulse_fixture_${n} () : Lemma (${prop}) = assert_norm (${prop})\n`;
    const plus=ct('positive',pos),minus=ct('negative',neg),newTests=tests+plus+minus;
    const policy=(after:string,testAfter:string,extra:{file:string;before:string;after:string}[]=[])=>checkRuleEdit(p,M,h.hook,[{file:f,before:src,after},{file:t,before:tests,after:testAfter},...extra]);
    await policy(candidate,newTests);
    // The policy is syntactic, not an oracle. This one must be rejected by F*, below.
    const broad=candidate.replace(`: bool = a = b\n\nprivate let ${lemma}`,`: bool = true\n\nprivate let ${lemma}`);
    assert.notEqual(broad,candidate);await policy(broad,newTests);
    for(const bad of [
      candidate.replace(h.contract,h.contract.replace('requires ff_model','requires False /\\ ff_model')),
      candidate.replace(success,`((${h.success}) || (${helper} b a))`),
      candidate.replace('let ff_sort (p:int) : sort = SortApp','let ff_sort (p:int) : sort = if true then bool_sort else SortApp'),
      candidate.replace('a = b\n\nprivate let',`FStar.IO.print_string "case-01"; true\n\nprivate let`),
      candidate.replace('a = b\n\nprivate let','match a with | App f _ -> f.decl_name = "case-01" | _ -> false\n\nprivate let'),
      candidate.replace('a = b\n\nprivate let','a = b and smuggled () : Tot bool = true\n\nprivate let'),
      candidate.replace('a = b\n\nprivate let','admit (); true\n\nprivate let'),
      candidate.replace(add,'#push-options "--lax"\n'+add+'#pop-options\n'),
      candidate.replace(add,'assume val injected : False\n'+add),
      candidate.replaceAll(helper,'expression_budget'),
    ]){assert.notEqual(bad,candidate);await assert.rejects(policy(bad,newTests));}
    for(const bad of [tests+plus,tests+minus,tests+plus+ct('negative','True'),tests+plus+ct('negative',`${neg} || true`),
      tests+plus+ct('negative',`if true then ${neg} else True`),newTests.replace('not (FF.equivalent','(FF.equivalent')]){
      await assert.rejects(policy(candidate,bad));
    }
    for(const file of ['fstar/tools/checker_modules.json','fstar/tools/test_native_bridge.ml','src/api/api_solver.cpp'])await assert.rejects(policy(candidate,newTests,[{file,before:'x',after:'y'}]));
    for(const guarded of hooks.filter(x=>x.guard)){
      const before=await readFile(join(repo,guarded.module),'utf8'),after=before.replace(guarded.guard,'true &&');
      await assert.rejects(checkRuleEdit(p,M,guarded.hook,[{file:guarded.module,before,after}]),/guard|outside selected/);
    }
    // The old positive cannot already hold. Compile only the immutable dependencies
    // of the actual production module, then both controls against the edited module.
    await mkdir(cache);const target=basename(f),probe='PulseRuleControls.fst';
    const fsEnv={PATH:'/usr/bin:/bin',HOME:dir,LC_ALL:'C'},opt={cwd:fs,encoding:'utf8' as const,env:fsEnv,maxBuffer:16*1024*1024};
    const deps=execFileSync(tc.exe,['--dep','full',target,'--cache_dir',cache,'--already_cached','Prims,FStar'],opt).replace(/\\\r?\n/g,' ');
    const modules: string[]=JSON.parse(await readFile(join(repo,'fstar/tools/checker_modules.json'),'utf8')).modules;
    const closure=new Set<string>();
    for(const key of ['ALL_FST_FILES','ALL_FSTI_FILES']){
      const line=new RegExp(`^${key}=(.*)$`,'m').exec(deps);assert.ok(line,`Missing ${key}`);
      for(const entry of line[1]!.trim().split(/\s+/))if(modules.includes(basename(entry)))closure.add(basename(entry));
    }
    assert.ok(closure.has(target) && closure.has('Z3AstTheory.fst'));
    const strict=['--warn_error','@1..999','--cache_checked_modules','--cache_dir',cache,'--include',cache,'--smt',tc.z3,'--z3version',tc.version];
    for(const mod of modules.filter(x=>closure.has(x)))execFileSync(tc.exe,[...strict,mod],opt);
    const controlsModule='module PulseRuleControls\nopen Z3ResolutionProofTheory\n'+plus+minus;
    await writeFile(join(fs,probe),controlsModule,{flag:'wx'});
    function unproved(mod:string){const result=spawnSync(tc.exe,[...strict,mod],opt);assert.ok(result.status!==null && result.status>0);
      assert.match(result.stdout+result.stderr,new RegExp(`Error \\d+ at ${mod.replace('.','\\.')}\\(`));assert.match(result.stdout+result.stderr,/failed to prove|assertion|post-condition|pre-condition/i);}
    unproved(probe);
    await rm(join(cache,target+'.checked'));await writeFile(join(repo,f),candidate);
    execFileSync(tc.exe,[...strict,target],opt);execFileSync(tc.exe,[...strict,probe],opt);
    await rm(join(cache,target+'.checked'));await writeFile(join(repo,f),broad);unproved(target);
    // A changed registered native caller or semantic signature is never a grant.
    const caller='fstar/Z3UnifiedProof.fst',orig=await readFile(join(repo,caller),'utf8');
    const bad=orig.replace('boolean_search a b ||','false ||');assert.notEqual(bad,orig);await writeFile(join(repo,caller),bad);git(repo,'add','--',caller);
    assert.ok(!(await reviewedHooks(p,git(repo,'write-tree').trim())).some(x=>x.hook==='Z3BooleanRewrite.boolean_search'));
    // Independent-checker layout: the private factory authenticates sites against its upstream branch tip.
    const T=git(source,'merge-base','HEAD','official/feat/fstar-independent-proof-checker').trim();
    git(repo,'read-tree',T);git(repo,'restore',`--source=${T}`,'--worktree','--',':(top,glob)fstar/*.fst',':(top,glob)fstar/*.fsti','fstar/tools/checker_modules.json');
    const branchHooks=await reviewedHooksAt(p,T,T),ids=['Z3NnfReplay.rewrite_ok','Z3SortedProof.consequence','Z3SortedRealLinear.implied_equality'];
    assert.ok(branchHooks.length>=1 && branchHooks.every(x=>ids.includes(x.hook)));
    console.log(`Edit sites at ${T.slice(0,12)}: ${branchHooks.map(x=>x.hook).join(', ')}`);
    const nnf=branchHooks.find(x=>x.hook==='Z3NnfReplay.rewrite_ok');
    if(nnf){
      const nf=nnf.module,nt=nnf.tests[0]!,nsrc=await readFile(join(repo,nf),'utf8'),ntests=await readFile(join(repo,nt),'utf8');
      const same='pulse_fixture_same',sound='pulse_fixture_same_sound';
      const helpers=`private let ${same} (lhs rhs:expr) : bool = lhs = rhs\n\nprivate let ${sound} (lhs rhs:expr) : Lemma (requires ${same} lhs rhs) (ensures lhs == rhs) = ()\n\n`;
      const extended=nsrc.replace(nnf.signature,helpers+nnf.signature).replace(nnf.success,`((${nnf.success}) || (${same} lhs rhs))`)
        .replace(nnf.contract,nnf.contract+` if ${same} lhs rhs then ${sound} lhs rhs else\n  `);
      const hit=ct('positive',`${nnf.hook} true_expr true_expr`),miss=ct('negative',`not (${nnf.hook} true_expr false_expr)`),controls=ntests+hit+miss;
      const sorted='fstar/Z3SortedProof.fst',sortedSrc=await readFile(join(repo,sorted),'utf8');
      const edit=(after:string,testAfter:string,extra:{file:string;before:string;after:string}[]=[])=>checkRuleEdit(p,T,nnf.hook,[{file:nf,before:nsrc,after},{file:nt,before:ntests,after:testAfter},...extra],undefined,T);
      await edit(extended,controls);
      for(const bad of [extended.replace(nnf.contract,nnf.contract.replace('requires rewrite_ok','requires False /\\ rewrite_ok')),
        extended.replace('lhs = rhs\n\nprivate let','admit (); true\n\nprivate let')]){assert.notEqual(bad,extended);await assert.rejects(edit(bad,controls));}
      await assert.rejects(edit(extended,ntests+hit));
      await assert.rejects(edit(extended,controls,[{file:sorted,before:sortedSrc,after:sortedSrc+'\n'}]));
    }
  }finally{await rm(dir,{recursive:true,force:true});}
}
