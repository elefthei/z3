import { join } from 'node:path';
import { existsSync } from 'node:fs';
import { setTimeout as sleep } from 'node:timers/promises';
import { isDeepStrictEqual as same } from 'node:util';
import { agent, graph, JuncoGraph, schedules, syntax, tools } from 'junco';
import { serveFactoryMonitor } from './factory-monitor.ts';
import { SqliteTracer } from 'junco-frontend-sqlite';
import type { TSchema } from 'typebox';
import topology from './continuous.yml' with {type:'text'};
import { openCollection, loadLadder } from './wf.ts';
import { acquire, current, next, paths, prepare, privateCampaignPaths, promotePrivateProof } from './state.ts';
import { check, oid, type Parent } from './publication.ts';
import { seal } from './discovery.ts';
import { recoveryTools } from './recovery-tools.ts';
import { startBaseline, openRepairRound } from './continuous-repair.ts';
import { openTargetRound } from './continuous-target.ts';
import { produceCertificates } from './continuous-certificates.ts';
import { prCandidateFailure } from './evaluation.ts';
import type { CampaignRuntime, ProofRound } from './continuous-types.ts';
import type { ProofTask } from './target.ts';

type Lane='certificates'|'checker';
type Event={lane:Lane;status:string;[k:string]:unknown};
type Action={event:Event;assignment?:{role:'ProofAuthor'|'TargetGenerator';task:ProofTask}};
type Target=Awaited<ReturnType<typeof openTargetRound>>;
const backoff=60_000;

// One outstanding completion per lane. A slow compiler cannot hold the solver lane at a scheduler barrier.
export class Completions {
  private items:Action[]=[];
  private wake?:()=>void;
  private jobs=new Map<Lane,Promise<void>>();
  constructor(private signal:AbortSignal) {}
  start(lane:Lane,op:()=>Promise<Action>) {
    check(!this.jobs.has(lane),'Duplicate '+lane+' job');
    const job=Promise.resolve().then(op).catch(error=>({event:{lane,status:'error',reason:String(error).slice(-1600)}})).then(result=>{
      this.jobs.delete(lane);if(this.signal.aborted)return;
      this.items.push(result);this.wake?.();
    });this.jobs.set(lane,job);
  }
  async take() {
    this.signal.throwIfAborted();
    if(!this.items.length) {
      const {promise:waiting,resolve}=Promise.withResolvers<void>(), wake=()=>resolve();
      this.wake=wake; this.signal.addEventListener('abort',wake,{once:true});
      try{await waiting;}finally{this.signal.removeEventListener('abort',wake);this.wake=undefined;}
    }
    this.signal.throwIfAborted();return this.items.shift()!;
  }
  async join() {await Promise.all(this.jobs.values());}
}

type Host={start():void; settled(role:'TargetGenerator'|'ProofAuthor',value:unknown):void; take():Promise<Action>; acknowledge(event:Event):void};
export const Factory:syntax.DeterministicNode<Host>=({context,edges,policy})=>new graph.nodes.Deterministic<TSchema,unknown>(async function*(){
  let input=yield [],sequence=0,previous:Event|undefined;
  const get=(id:string)=>{const a=input.messages.get(graph.EdgeId.create(id))??[];check(a.length<=1,'Duplicate '+id);return a[0];};
  const send=(id:string,payload:unknown)=>graph.Message.create(edges.get(id)!,payload);
  while(true){
    const boot=get('boot'),credit=get('next-target'),proposal=get('target-proposed'),author=get('author-settled');
    if(proposal!==undefined)context.settled('TargetGenerator',proposal);
    if(author!==undefined)context.settled('ProofAuthor',author);
    if(boot!==undefined || credit!==undefined){
      if(boot!==undefined){check(!previous && sequence===0 && credit===undefined && boot===0,'Repeated bootstrap');context.start();}
      else { check(previous && credit===sequence,'Out-of-order factory credit'); context.acknowledge(previous); }
      const a=await context.take(); previous=a.event;
      const batch=[send('measured-outcome',{...a.event,sequence:++sequence})];
      if(a.assignment) batch.push(send(a.assignment.role==='ProofAuthor'?'proof-task':'measured-targets',a.assignment.task));
      input=yield batch;
    }else{check(proposal!==undefined||author!==undefined,'Empty factory delivery');input=yield [];}
  }
},policy);
export const Record:syntax.DeterministicNode<Host>=({edges,policy})=>new graph.nodes.Deterministic<TSchema,unknown>(async function*(){
  let input=yield [],sequence=0;
  while(true){const rows=input.messages.get(graph.EdgeId.create('measured-outcome'));check(rows?.length===1,'Expected one outcome');
    const e=rows[0] as Event & {sequence:number};check(e.sequence===++sequence,'Out-of-order outcome');
    console.log(JSON.stringify(e));
    input=yield [graph.Message.create(edges.get('round-verdict')!,e),graph.Message.create(edges.get('next-target')!,sequence)];
  }
},policy);

function factoryHost(rt:CampaignRuntime){
  const q=new Completions(rt.signal);
  const delay=(ms:number)=>ms?sleep(ms,undefined,{signal:rt.signal}):Promise.resolve();
  let certOrdinal=0,ordinal=0,iteration=0,round:ProofRound|undefined,target:Target|undefined;
  let expected:'TargetGenerator'|'ProofAuthor'|undefined,advances=false;
  function certificate(ms=0){q.start('certificates',async()=>{await delay(ms);const r=await produceCertificates(rt,certOrdinal);check(r.ordinal===certOrdinal,'Wrong proof cohort');certOrdinal++;return {event:{...r,lane:'certificates',status:'measured'}};});}
  function finish(outcome:'verified'|'exhausted'|'deferred'|'empty',reason:string):Action{
    const id=target?.targetId??null, n=advances?ordinal:null, ok=outcome==='verified';
    const run=join(rt.paths.state,'runs',String(iteration));
    seal(join(run,'result.json'),{iteration,ok,accepted_change:Number(ok),commit:ok?rt.parent.P:null,reason});
    seal(join(run,'round-verdict.json'),{iteration,ordinal:n,outcome,targetId:id,head:rt.parent.P});
    round?.close();round=target=undefined;expected=undefined;if(advances)ordinal++;
    return {event:{lane:'checker',status:outcome,iteration,ordinal:n,id,reason,head:rt.parent.P}};
  }
  function hand(role:'TargetGenerator'|'ProofAuthor',task:ProofTask):Action{
    check(!expected,'Grant already in use');expected=role;
    return {event:{lane:'checker',status:'assigned',iteration,ordinal:advances?ordinal:null,role,taskId:task.taskId},assignment:{role,task}};
  }
  function begin(ms=0){q.start('checker',async()=>{
    await delay(ms);iteration=next(rt.paths);advances=false;
    const base=await startBaseline(rt);
    if(base.before.buildOk){check(!prCandidateFailure(base.before),'Incomplete green checker control');advances=true;
      target=await openTargetRound(rt,iteration,ordinal,base.out,base.before);round=target;const task=await target.generate();return task?hand('TargetGenerator',task):finish('empty',target.reason);
    }
    const repair=await openRepairRound(rt,iteration,base);round=repair;const task=await repair.start();return task?hand('ProofAuthor',task):finish('exhausted','No admissible compiler repair');
  });}
  return {
    start(){certificate();begin();},take:()=>q.take(),
    grant:()=>expected==='ProofAuthor'?round?.grant():undefined,
    settled(role:'TargetGenerator'|'ProofAuthor',value:unknown){check(expected===role && round,'Stale agent settlement');expected=undefined;
      q.start('checker',async()=>{
        if(role==='TargetGenerator'){check(target,'No measured target');const task=await target.propose(value);return task?hand('ProofAuthor',task):finish('deferred',target.reason);}
        const v=await round!.assess(value);return v.task?hand('ProofAuthor',v.task):finish(v.outcome==='verified'?'verified':v.outcome==='deferred'?'deferred':'exhausted',v.reason);
      });
    },
    acknowledge(e:Event){
      if(e.lane==='certificates'){certificate(e.status==='error'?backoff:0);return;}
      if(e.status==='assigned')return;
      if(e.status==='error'){
        // Ambiguity after a grant is not authority to retry or advance the private tip. The solver lane keeps working.
        round?.close();expected=undefined;
        const dir=join(rt.paths.state,'runs',String(iteration));
        if(!iteration || current(rt.paths)!==iteration || existsSync(join(dir,'repair-attempts')) ||
           existsSync(join(dir,'discovery','generator.json')) || existsSync(join(dir,'private-promotion.json')) ||
           existsSync(join(dir,'result.json')) || existsSync(join(dir,'round-verdict.json'))) {
          console.error('Checker lane suspended after an ambiguous transition; certificate production continues:',e.reason);return;
        }
        advances=existsSync(join(dir,'discovery','round.json'));
        finish('deferred',String(e.reason));
      }
      begin(e.status==='error'||e.status==='exhausted'&&!advances||advances&&ordinal%6===0&&e.status!=='verified'?backoff:0);
    },
    async close(){round?.close();expected=undefined;await q.join();}
  };
}

export async function main(){
  process.umask(0o077);const local=paths(),raw:Parent=JSON.parse(process.env.PULSE_PARENT??'null');
  const parent={H:oid(raw.H),M:oid(raw.M),P:oid(raw.P)};check(parent.P===local.base && local.maxCases===0,'Wrong clean seed or control limit');
  const ac=new AbortController(),stop=()=>ac.abort();for(const e of ['SIGTERM','SIGINT'])process.once(e,stop);
  const resources:(()=>unknown|Promise<unknown>)[]=[];
  try{
    resources.push(acquire(local));check(await prepare(local,ac.signal)===parent.P && current(local)===0,'Refusing to resume an old factory');
    const p=await privateCampaignPaths(local,parent,ac.signal),collection=await openCollection(p);resources.push(()=>collection.close());
    const tracePath=join(p.state,'frontend.sqlite'),db=SqliteTracer.open(tracePath);resources.push(()=>db.close());
    const front=serveFactoryMonitor(tracePath);resources.push(()=>front.close());
    const rt:CampaignRuntime={paths:p,parent,collection,recorder:()=>undefined,signal:ac.signal,promote:async(w,t,patch)=>{rt.parent=await promotePrivateProof(p,rt.parent,w,t,patch,ac.signal);}};
    const host=factoryHost(rt);
    const editor=await tools.ToolCollection.create(p.worktree,{policy:tools.LockPolicy,extend:async()=>({tools:recoveryTools(host.grant),close:async()=>{}})});resources.push(()=>editor.close());
    const id=graph.NodeId.create,roles={ProofAuthor:['edit_proof','read_proof'],TargetGenerator:[]};
    const doc=syntax.parse(topology,{sourceName:'continuous.yml'});
    const x=await JuncoGraph.fromYaml(doc,{args:{cwd:p.worktree,context:host,collection,signal:ac.signal,tracers:[db],code:{Factory,Record},tools:new Map([[id('ProofAuthor'),editor]]),agentOptions:new Map(Object.entries(roles).map(([role,activeToolNames])=>[id(role),{activeToolNames}]))},parameters:{scheduler:()=>schedules.strength((_s,n)=>n==='ProofAuthor'?'xhigh':'high',schedules.parallel()),ladder:await loadLadder(ac.signal)}});
    resources.push(()=>x.graph.close(),()=>host.close());
    for(const [role,names] of Object.entries(roles)){const m=x.graph.getNode(id(role))?.state;check(m instanceof agent.JuncoAgent && same(m.getTools().map(t=>t.name).sort(),[...names].sort()) && same(m.getActiveTools().map(t=>t.name).sort(),[...names].sort()),`Unapproved ${role} tools`);}
    rt.trace=e=>{for(const t of x.graph.tracers)t.process?.(x.graph,id('Factory'),e);};
    // The sink exposes a pull API; the tracer has already seen these messages. Do not retain the entire run twice.
    const ack=host.acknowledge.bind(host);host.acknowledge=e=>{x.graph.sink.drain(m=>check(m.id==='round-verdict','Unexpected streaming output'));ack(e);};
    x.graph.source.enqueue({messages:new Map([[graph.EdgeId.create('start'),[0]]]),values:new Map()});
    console.log(`Continuous private proof factory: http://0.0.0.0:3000/ state=${p.state} parent=${parent.P}`);
    await x.run({signal:ac.signal});check(ac.signal.aborted,'Unexpected continuous graph quiescence');
  }catch(error){if(!ac.signal.aborted)throw error;}
  finally{ac.abort();const errors=[];for(const close of resources.reverse())try{await close();}catch(e){errors.push(e);}for(const e of ['SIGTERM','SIGINT'])process.off(e,stop);if(errors.length)throw new AggregateError(errors,'Factory close');}
}
if(import.meta.main)await main();
