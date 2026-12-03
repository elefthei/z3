import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { graph, JuncoGraph, schedules, syntax } from 'junco';
import { ModelRuntime } from '@earendil-works/pi-coding-agent';
import { contentText, fauxAssistantMessage, fauxProvider, InMemoryCredentialStore } from '@earendil-works/pi-ai';
import { Completions, Factory, pushToPr, Record, type Event } from './continuous.ts';
import { card } from './factory-cards.ts';
import source from './continuous.yml' with {type:'text'};

// One real graph run, not 105 invocations. End only by external cancellation.
const ac=new AbortController(),q=new Completions(ac.signal),dir=mkdtempSync(join(tmpdir(),'pulse-continuous-'));
const provider='private-graph-test',credentials=new InMemoryCredentialStore();
await credentials.modify(provider,async()=>({type:'api_key',key:'offline'}));
const models=await ModelRuntime.create({credentials,modelsPath:null,allowModelNetwork:false,refreshOnCreate:false}),faux=fauxProvider({api:provider,provider,models:[{id:'offline',reasoning:true}]});models.registerNativeProvider(faux.provider);
const rung={model:`${provider}/offline`,thinking:'high'} as const,ladder=new schedules.ModelLadder(models,{smol:rung,low:rung,med:rung,high:rung,xhigh:rung});
let boots=0, measured=0, proposed=0, authored=0, acknowledged=0;
const task=graph.nodes.Task.create({kind:'prompt',text:'Diagnose the fixture obligation.',spec:'Return a diagnosis.'});
const stub=(lane:Event['lane'],status:string,line:string):Event=>({...card(lane==='checker'?'checker':'proofs',[line],'Fixture card.'),lane,status,next:`fixture after ${line}`,details:{}});
const assigned=()=>({event:stub('checker','assigned','assigned'),assignment:{role:'TargetGenerator' as const,task}});
const cert=()=>q.start('certificates',async()=>({event:stub('certificates','measured',`cohort #${measured++}`)}));
const host:Parameters<typeof Factory>[0]['context']={start(){boots++;q.start('checker',async()=>assigned());cert();},take:()=>q.take(),publish:async()=>assert.fail('Only a verified checker round publishes'),running:lane=>`fixture ${lane} status`,acknowledge(e){acknowledged++;if(e.lane==='certificates')cert();if(acknowledged>=110 && authored===2)ac.abort();},settled(role,value){
  assert.equal(syntax.finalText(value,role),'settled');
  if(role==='TargetGenerator')proposed++;else{authored++;q.post({event:stub('checker','started',`verifying ${authored}`)});}
  if(authored<2)q.start('checker',async()=>({event:stub('checker','assigned','author'),assignment:{role:'ProofAuthor',task:{...task,text:authored?'Rejected: counterexample B; revise your previous attempt.':task.text}}}));
}};
// Observe every credit Record sends back: each must be a readable card in sequence.
const credits:{sequence:number;text:string;kind:string;lane:string}[]=[],checkerStatuses:string[]=[];
const spy={startRun:()=>({startNode:()=>({end(){},fail(){}}),end(){},fail(){}}),publish(_g:unknown,_n:unknown,edge:string,payload:unknown){
  if(edge==='next-target')credits.push(payload as typeof credits[number]);
  if(edge==='measured-outcome' && (payload as Event).lane==='checker')checkerStatuses.push((payload as Event).status);}};
faux.setResponses(Array.from({length:3},(_,i)=>ctx=>{const s=ctx.messages.filter(m=>m.role==='user').map(m=>contentText(m.content)).join('\n');assert.ok(s.includes(task.taskId));if(i===2)assert.ok(s.includes('counterexample B'));return fauxAssistantMessage('settled');}));
const x=await JuncoGraph.fromYaml(syntax.parse(source),{args:{cwd:dir,context:host,code:{Factory,Record},signal:ac.signal,tracers:[spy],agentOptions:new Map(['TargetGenerator','ProofAuthor'].map(n=>[graph.NodeId.create(n),{activeToolNames:[]}]))},parameters:{scheduler:()=>schedules.parallel(),ladder}});
try {x.graph.source.enqueue({messages:new Map([[graph.EdgeId.create('start'),[card('proofs',['boot proofs'],'Fixture card.'),card('checker',['boot checker'],'Fixture card.')]]]),values:new Map()});
  await x.run({signal:ac.signal}).catch(e=>{if(!ac.signal.aborted)throw e;});
  assert.ok(ac.signal.aborted);assert.equal(boots,1);assert.equal(proposed,1);assert.equal(authored,2);assert.ok(measured>100);
  assert.deepEqual(checkerStatuses,['assigned','assigned','started','assigned','started']);
  assert.ok(credits.length>200 && credits.length%2===0);
  for(let i=0;i<credits.length;i+=2){const a=credits[i]!,b=credits[i+1]!;
    assert.equal(a.sequence,i/2+1);assert.equal(b.sequence,i/2+1);
    assert.deepEqual([a.lane,b.lane].sort(),['certificates','checker']);
    assert.equal(a.kind,a.lane==='checker'?'checker':'proofs');
    assert.match(a.text,/^fixture after /);assert.equal(b.text,`fixture ${b.lane} status`);}
}finally{ac.abort();await x.graph.close();rmSync(dir,{recursive:true});}
console.log(`Continuous graph: one bootstrap, ${measured} solver credits, ${credits.length} lane cards (two lane cards per credit), rejected author revisited on same task, manual abort`);

// A verified private range lands on the PR branch as one fast-forward commit; a conflict pushes nothing.
const pr=mkdtempSync(join(tmpdir(),'pulse-pr-push-'));
try {
  const git=(cwd:string,...a:string[])=>execFileSync('/usr/bin/git',['-c','user.name=t','-c','user.email=t@t',...a],{cwd,encoding:'utf8'}).trim();
  const remote=join(pr,'remote.git'),priv=join(pr,'private'),pub=join(pr,'pub');
  git(pr,'init','-q','-b','main',priv);writeFileSync(join(priv,'A.fst'),'a\n');git(priv,'add','.');git(priv,'commit','-qm','base');const base=git(priv,'rev-parse','HEAD');
  git(pr,'clone','-q','--bare',priv,remote);git(remote,'branch','-m','main','pr');
  git(pr,'clone','-q','-b','pr',remote,pub);writeFileSync(join(pub,'README.md'),'workflow\n');git(pub,'add','.');git(pub,'commit','-qm','workflow');git(pub,'push','-q','origin','pr');
  writeFileSync(join(priv,'A.fst'),'a proved\n');git(priv,'commit','-qam','p1');writeFileSync(join(priv,'B.fst'),'b\n');git(priv,'add','.');git(priv,'commit','-qm','p2');
  const tip=git(priv,'rev-parse','HEAD'),before=git(remote,'rev-parse','pr'),signal=new AbortController().signal,dir=join(pr,'publish');
  const r=await pushToPr({repo:priv,dir,from:base,tip,message:'Verified Pulse proof: fixture',signal,remote,branch:'pr'});
  assert.deepEqual(r.files,['A.fst','B.fst']);assert.equal(git(remote,'rev-parse','pr'),r.commit);assert.equal(git(remote,'rev-parse','pr^'),before);
  assert.equal(git(remote,'show','pr:A.fst'),'a proved');assert.equal(git(remote,'show','pr:README.md'),'workflow');
  git(pub,'pull','-q','--ff-only');writeFileSync(join(pub,'A.fst'),'other\n');git(pub,'commit','-qam','conflict');git(pub,'push','-q','origin','pr');
  writeFileSync(join(priv,'A.fst'),'a proved twice\n');git(priv,'commit','-qam','p3');const tip2=git(priv,'rev-parse','HEAD'),head=git(remote,'rev-parse','pr');
  await assert.rejects(pushToPr({repo:priv,dir,from:tip,tip:tip2,message:'x',signal,remote,branch:'pr'}));
  assert.equal(git(remote,'rev-parse','pr'),head);assert.equal(git(dir,'status','--porcelain'),'');
}finally{rmSync(pr,{recursive:true});}
console.log('PR push: one fast-forward commit per verified range; a conflict pushes nothing');
