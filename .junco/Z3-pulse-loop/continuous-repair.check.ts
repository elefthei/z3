// Real proof parser, grants, patch capture and retry seals; only the expensive native measurements are synthetic.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fauxAssistantMessage } from '@earendil-works/pi-ai';
import { spyOn } from 'bun:test';
import * as evals from './evaluation.ts';
import * as state from './state.ts';
import { openRepairRound, startBaseline, type RepairRound } from './continuous-repair.ts';
import type { CampaignRuntime } from './continuous-types.ts';
import { digest } from './publication.ts';

export async function checkContinuousRepair(){
  const tmp=await mkdtemp(join(process.env.PULSE_CHECK_TMPDIR??tmpdir(),'private-repair-check-')),repo=join(tmp,'source');
  const file='fstar/Z3PrivateFixture.fst',test='fstar/Z3PrivateFixtureTests.fst';
  const source='module Z3PrivateFixture\nlet first (x:nat) : Lemma (x >= 0) =\n  assert (x >= 0)\n';
  const tests='module Z3PrivateFixtureTests\nlet second () : Lemma True =\n  assert (1 >= 0)\n';
  const git=(cwd:string,...args:string[])=>execFileSync('/usr/bin/git',['-c','core.hooksPath=/dev/null','-c','user.name=Private fixture','-c','user.email=fixture@localhost',...args],{cwd,encoding:'utf8',env:{PATH:'/usr/bin:/bin',GIT_CONFIG_NOSYSTEM:'1',GIT_CONFIG_GLOBAL:'/dev/null'}}).trimEnd();
  const edits=source.replace('  assert','  let y:nat = x in\n  assert (y == x);\n  assert');
  const testEdit=(n:number)=>tests.replace('  assert',`  assert (${n} > 0);\n  assert`);
  const failed=(isTest:boolean)=>`* Error 19 at ${isTest?'Z3PrivateFixtureTests.fst(3,2-3,8)':'Z3PrivateFixture.fst(3,2-3,8)'}:\n  - Failed to prove: fixture goal\n${isTest?'Z3PrivateFixtureTests.second':'Z3PrivateFixture.first'}, profiled FStarC.TypeChecker.Tc.process_one_decl: 1 ms\nF*${isTest?'/Pulse regressions':' verification'} failed: ${isTest?'Z3PrivateFixtureTests.fst':'Z3PrivateFixture.fst'}\n`;
  try{
    await mkdir(join(repo,'fstar/tools'),{recursive:true});await writeFile(join(repo,file),source);await writeFile(join(repo,test),tests);
    await writeFile(join(repo,'fstar/tools/checker_modules.json'),JSON.stringify({modules:['Z3PrivateFixture.fst'],tests:['Z3PrivateFixtureTests.fst'],cherry_modules:[]}));
    git(repo,'init','--template=','-q');git(repo,'add','.');git(repo,'commit','-qm','New synthetic fixture');
    const P=git(repo,'rev-parse','HEAD');git(repo,'update-ref',`refs/pulse/parents/${P}/${P}`,P);
    const id='a'.repeat(64),seals={red:'{"synthetic":"red"}\n',green:'{"synthetic":"green"}\n'};
    let n=1,round:RepairRound|undefined,baselineBuilds=0,nativeBuilds=0,promotions=0;
    const reading=spyOn(state,'current').mockImplementation(()=>n);
    const privateState=spyOn(state,'isPrivateCampaign').mockImplementation(p=>p.repo===repo && p.state.startsWith(tmp+'/'));
    const identity=spyOn(evals,'evaluatorIdentity').mockResolvedValue(id);
    const protectedInputs=spyOn(evals,'validatePatch').mockImplementation(async(_p,base,w)=>{
      assert.equal(base,P);assert.ok(git(w,'diff','--cached','--name-only',P).split('\n').every(f=>[file,test].includes(f)));
    });
    const failedEvidence=spyOn(evals,'failedBuildEvidence').mockImplementation(async(out,sha,tree,upstream,evaluator,clean)=>{
      assert.equal(sha,P);assert.equal(tree,git(repo,'rev-parse',`${P}^{tree}`));assert.equal(upstream,P);assert.equal(evaluator,id);assert.ok(clean);
      assert.equal(await readFile(join(out,'failed-build.json'),'utf8'),seals.red);
      return {file,source,log:failed(false),inventory:seals.red};
    });
    const build=spyOn(evals,'regress').mockImplementation(async(p,out,_signal,run,cache)=>{
      assert.ok(run);assert.equal(cache,undefined,'never import a failed or historical cache');
      const sha=git(p.worktree,'rev-parse','HEAD'),tree=git(p.worktree,'write-tree');
      let ok=sha!==P;
      if(p.worktree===repo)baselineBuilds++;
      else{
        assert.equal(round!.grant(),undefined,'author access revoked during independent evaluation');
        assert.equal(await readFile(join(p.worktree,file),'utf8'),edits);nativeBuilds++;
        ok=(await readFile(join(p.worktree,test),'utf8'))===testEdit(2);
      }
      const log=ok?'fixture measured a green native build':failed(p.worktree!==repo);
      await mkdir(out,{recursive:true});await writeFile(join(out,'build.log'),log,{flag:'wx'});
      await writeFile(join(out,ok?'evidence.json':'failed-build.json'),ok?seals.green:seals.red,{flag:'wx'});
      await writeFile(join(out,'build.json'),JSON.stringify({sha,tree,evaluator:id,exit_code:ok?0:1,build_log_sha256:digest(log)}),{flag:'wx'});return ok;
    });
    const analysis=spyOn(evals,'analyze').mockImplementation(async(_p,out,sha)=>{
      const b=JSON.parse(await readFile(join(out,'build.json'),'utf8')),ok=b.exit_code===0;
      assert.equal(b.sha,sha);
      const cases:evals.Analysis['cases']={},counts:Record<string,number>={};
      if(ok){for(let i=0;i<242;i++)cases[`synthetic/${i}`]={outcome:'ACCEPT',wall:0};counts.ACCEPT=242;}
      return {sha,tree:b.tree,evaluator:id,buildOk:ok,ciPass:ok,tested:ok?242:0,cases,counts,evidenceSha256:digest(ok?seals.green:seals.red),
        pending:0,proofNodes:0,checkMs:0,solveMs:0,statsCases:0,families:[],lemmas:2,assumed:0};
    });
    try{
      async function runtime(name:string,stop:AbortController):Promise<CampaignRuntime>{
        const dir=join(tmp,name);await mkdir(join(dir,'runs','1'),{recursive:true,mode:0o700});
        const rt:CampaignRuntime={paths:{...state.paths(),state:dir,repo,worktree:repo,reviewedUpstream:P},parent:{P,M:P,H:P},collection:undefined,recorder:()=>undefined,signal:stop.signal,
          async promote(w,tree,patch){assert.equal(round!.grant(),undefined);assert.equal(tree,git(w,'write-tree'));
            git(repo,'apply','--index','--',patch);assert.equal(git(repo,'write-tree'),tree);git(repo,'commit','-qm','Synthetic private fixture promotion');
            const head=git(repo,'rev-parse','HEAD');git(repo,'update-ref',`refs/pulse/parents/${head}/${P}`,head);rt.parent={P:head,H:head,M:P};promotions++;}};
        return rt;
      }
      const abort=new AbortController(),cancel=await runtime('cancel',abort),red=await startBaseline(cancel);
      round=await openRepairRound(cancel,n,red);await round.start();const revoked=round.grant()!;assert.ok(revoked.active());
      abort.abort(new Error('stop'));assert.ok(!revoked.active());assert.equal(round.grant(),undefined);
      await assert.rejects(round.assess(fauxAssistantMessage('late')),/stop/);round.close();assert.equal(nativeBuilds,0);
      const rt=await runtime('run',new AbortController()),before=await startBaseline(rt);
      assert.deepEqual(await startBaseline(rt),before);assert.equal(baselineBuilds,2);
      await assert.rejects(openRepairRound(rt,n,{...before,out:red.out}),/same-run/);
      round=await openRepairRound(rt,n,before);const first=await round.start();assert.ok(first);
      const initial=round.grant()!;assert.ok(initial.editable.has(test));await writeFile(join(initial.root,file),edits);
      const second=await round.assess(fauxAssistantMessage('First proof edit.'));assert.equal(second.outcome,'retry');assert.ok(second.task);
      assert.equal(second.task.taskId,first.taskId);assert.match(second.task.text,/^Checkpoint rejected[^\n]+Z3PrivateFixtureTests.second/);assert.ok(!initial.active());
      assert.match(second.task.history[0]!.handoff,/^\* Error 19 at Z3PrivateFixtureTests\.fst/);
      assert.equal(await readFile(join(round.grant()!.root,file),'utf8'),edits,'a verified prefix survives a later failed test');
      await writeFile(join(round.grant()!.root,test),testEdit(1));
      const third=await round.assess(fauxAssistantMessage('A distinct checked-test edit.'));assert.equal(third.outcome,'retry');
      assert.equal(third.task?.taskId,first.taskId);assert.equal(third.task?.history.length,2);
      const repeated=await round.assess(fauxAssistantMessage('No new edit to this seeded checkout.'));
      assert.equal(repeated.outcome,'exhausted');assert.match(repeated.reason,/Repeated rejected/);assert.equal(nativeBuilds,2);assert.equal(round.grant(),undefined);
      await assert.rejects(round.assess(fauxAssistantMessage('duplicate')),/Stale/);round.close();
      n++;await mkdir(join(rt.paths.state,'runs',String(n)),{mode:0o700});round=await openRepairRound(rt,n,await startBaseline(rt));
      const resumed=await round.start();assert.equal(resumed?.taskId,first.taskId);assert.match(resumed!.text,/Repeated rejected/);
      const final=round.grant()!;assert.equal(await readFile(join(final.root,file),'utf8'),source,'duplicate patch was not installed as a seed');
      await writeFile(join(final.root,file),edits);await writeFile(join(final.root,test),testEdit(2));
      const accepted=await round.assess(fauxAssistantMessage('Different guarded proof steps.'));assert.equal(accepted.outcome,'verified');
      round.close();assert.ok(!final.active());assert.equal(promotions,1);assert.equal(nativeBuilds,3);
      const after=await startBaseline(rt);assert.notEqual(after.out,before.out);assert.equal(after.before.sha,rt.parent.P);assert.ok(after.before.buildOk);
      assert.equal(baselineBuilds,3,'new tip gets its own fresh control, not the successful candidate report');
    }finally{analysis.mockRestore();build.mockRestore();failedEvidence.mockRestore();protectedInputs.mockRestore();identity.mockRestore();privateState.mockRestore();reading.mockRestore();}
  }finally{await rm(tmp,{recursive:true,force:true});}
}
if(import.meta.main)await checkContinuousRepair();
