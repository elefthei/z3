// Exercise a real Junco delivery with already measured native evidence, never a paid model or an edit tool.
import assert from 'node:assert/strict';
import { graph, JuncoGraph, schedules } from 'junco';
import { ModelRuntime } from '@earendil-works/pi-coding-agent';
import { contentText, fauxAssistantMessage, fauxProvider, InMemoryCredentialStore } from '@earendil-works/pi-ai';
import { reviewedHooks, RULE_REFERENCE } from './rule-edit.ts';
import { paths } from './state.ts';
import { witnessPage, type Observation, type Selection } from './discovery.ts';
import { targetTask } from './target.ts';

export async function checkNativeActivation(selection:Selection,observed:Observation,checker:string,cwd:string) {
  const w=witnessPage(selection.cohort,observed,new Map()).offered[0]; assert.ok(w);
  const p=paths(),repo=process.env.PULSE_RULE_FIXTURE_REPO??p.repo;
  const h=(await reviewedHooks({...p,repo,worktree:repo},RULE_REFERENCE))[0]!;
  const task=targetTask({header:{cohort:w.cohort,iteration:1},selection},checker,w,h,{iteration:1,id:w.id,hook:h.hook,obligation:'Determine whether this rule is representable',positive:'Matching operands with equal sorts',negative:'Nonmatching operands with different sorts'});
  const provider='pulse-native-activation',credentials=new InMemoryCredentialStore();
  await credentials.modify(provider,async()=>({type:'api_key',key:'offline-fixture'}));
  const models=await ModelRuntime.create({credentials,modelsPath:null,allowModelNetwork:false,refreshOnCreate:false}),faux=fauxProvider({api:provider,provider,models:[{id:'reader',reasoning:true}]});
  models.registerNativeProvider(faux.provider);
  const rung={model:`${provider}/reader`,thinking:'high'} as const,ladder=new schedules.ModelLadder(models,{smol:rung,low:rung,med:rung,high:rung,xhigh:rung});
  let received=false;
  faux.setResponses([ctx=>{
    const user=ctx.messages.filter(m=>m.role==='user').map(m=>contentText(m.content)).join('\n');
    received=[task.taskId,w.id,w.verdict,w.ruleOrStage].every(s=>user.includes(s));
    return fauxAssistantMessage('Read the assignment; no edit.');
  }]);
  const x=await JuncoGraph.fromYaml({graph:{source:{routes:{start:['assigned']}},nodes:{ProofAuthor:{kind:'agent',repeat:1,prompt:'Read the measured witness.'}},edges:[{from:'$source',to:'ProofAuthor',kind:'message',id:'assigned',schema:{}},{from:'ProofAuthor',to:'$sink',schema:{}}]}},{args:{cwd,agentOptions:new Map([[graph.NodeId.create('ProofAuthor'),{activeToolNames:[]} ]])},parameters:{scheduler:()=>schedules.parallel(),ladder}});
  try { x.graph.source.enqueue({messages:new Map([[graph.EdgeId.create('start'),[task]]]),values:new Map()}); await x.run(); assert.ok(received,'Native diagnostic missing from ProofAuthor activation'); }
  finally {await x.graph.close();}
  console.log(JSON.stringify({fixture:'model-free author activation',taskId:task.taskId,id:w.id,rule:w.ruleOrStage,verdict:w.verdict,count:w.familyCount}));
}
