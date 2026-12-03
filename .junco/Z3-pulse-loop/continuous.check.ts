import assert from 'node:assert/strict';
import { mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { graph, JuncoGraph, schedules, syntax } from 'junco';
import { ModelRuntime } from '@earendil-works/pi-coding-agent';
import { contentText, fauxAssistantMessage, fauxProvider, InMemoryCredentialStore } from '@earendil-works/pi-ai';
import { Completions, Factory, Record, type Event } from './continuous.ts';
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
const stub=(lane:Event['lane'],status:string,line:string):Event=>({...card(lane==='checker'?'checker':'proofs',[line],'Fixture card.'),lane,status,next:`Next: fixture after ${line}.`,details:{}});
const assigned=()=>({event:stub('checker','assigned','assigned'),assignment:{role:'TargetGenerator' as const,task}});
const cert=()=>q.start('certificates',async()=>({event:stub('certificates','measured',`cohort #${measured++}`)}));
const host:Parameters<typeof Factory>[0]['context']={start(){boots++;q.start('checker',async()=>assigned());cert();},take:()=>q.take(),acknowledge(e){acknowledged++;if(e.lane==='certificates')cert();if(acknowledged>=110 && authored===2)ac.abort();},settled(role,value){
  assert.equal(syntax.finalText(value,role),'settled');
  if(role==='TargetGenerator')proposed++;else authored++;
  if(authored<2)q.start('checker',async()=>({event:stub('checker','assigned','author'),assignment:{role:'ProofAuthor',task:{...task,text:authored?'Rejected: counterexample B; revise your previous attempt.':task.text}}}));
}};
// Observe every credit Record sends back: each must be a readable card in sequence.
const credits:{sequence:number;text:string;kind:string}[]=[];
const spy={startRun:()=>({startNode:()=>({end(){},fail(){}}),end(){},fail(){}}),publish(_g:unknown,_n:unknown,edge:string,payload:unknown){if(edge==='next-target')credits.push(payload as typeof credits[number]);}};
faux.setResponses(Array.from({length:3},(_,i)=>ctx=>{const s=ctx.messages.filter(m=>m.role==='user').map(m=>contentText(m.content)).join('\n');assert.ok(s.includes(task.taskId));if(i===2)assert.ok(s.includes('counterexample B'));return fauxAssistantMessage('settled');}));
const x=await JuncoGraph.fromYaml(syntax.parse(source),{args:{cwd:dir,context:host,code:{Factory,Record},signal:ac.signal,tracers:[spy],agentOptions:new Map(['TargetGenerator','ProofAuthor'].map(n=>[graph.NodeId.create(n),{activeToolNames:[]}]))},parameters:{scheduler:()=>schedules.parallel(),ladder}});
try {x.graph.source.enqueue({messages:new Map([[graph.EdgeId.create('start'),[0]]]),values:new Map()});
  await x.run({signal:ac.signal}).catch(e=>{if(!ac.signal.aborted)throw e;});
  assert.ok(ac.signal.aborted);assert.equal(boots,1);assert.equal(proposed,1);assert.equal(authored,2);assert.ok(measured>100);
  assert.ok(credits.length>100);
  credits.forEach((c,i)=>{assert.equal(c.sequence,i+1);assert.equal(c.kind,'next');assert.match(c.text,/^Next: /);});
}finally{ac.abort();await x.graph.close();rmSync(dir,{recursive:true});}
console.log(`Continuous graph: one bootstrap, ${measured} solver credits, ${credits.length} readable next-target cards, rejected author revisited on same task, manual abort`);
