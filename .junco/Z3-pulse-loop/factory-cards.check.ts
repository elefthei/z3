import assert from 'node:assert/strict';
import type { Analysis } from './evaluation.ts';
import type { RepairSummary, TargetSummary } from './continuous-types.ts';
import type { Witness } from './discovery.ts';
import { baselineCard, card, errorCard, laneCard, proofsCard, repairCard, selectedCard, solverCard, startedCard, targetsCard, verdictCard, type Card } from './factory-cards.ts';

// The Monitor's task predicate (junco-frontend client/state.ts isTask): only such payloads render as Spec/Text.
const isTask=(p:unknown)=>typeof p==='object' && p!==null && typeof (p as Card).text==='string' && typeof (p as Card).kind==='string' &&
  typeof (p as Card).taskId==='string' && typeof (p as Card).spec==='string' && Array.isArray((p as Card).deps) && Array.isArray((p as Card).history);
const first=(c:Card)=>c.text.split('\n')[0]!;
const cards:Card[]=[];
const keep=(c:Card)=>(cards.push(c),c);

const proofs=keep(proofsCard({cohort:'qfff',ordinal:150,proved:19,attempted:25,selected:25,proofChecked:19,counts:{proved:19,timeout:6},seed:'certificate:s:150',
  corpusCommit:'abc',solver:{version:'Z3 version 4.15.5 - 64 bit'},artifactBytes:58000,distinctProofs:19,
  examples:{proved:[{path:'QF_FF/field-17/case-02.smt2',checkIndex:1,unsatOrdinal:1,bytes:3053,sha256:'5ec1cc3f592b'+'0'.repeat(52),verification:'native-ff-replay'}],
    open:[{path:'QF_FF/x.smt2',checkIndex:2,status:'timeout'},{path:'QF_FF/y.smt2',status:'incomplete',reason:'cohort-time-limit'}],openTotal:6}}));
assert.equal(first(proofs),'qfff #150: 19 proof terms from 25 of 25 inputs, 19 replay-checked');
assert.ok(proofs.text.includes('QF_FF/field-17/case-02.smt2 · check 1 · UNSAT #1 · 3053 B · 5ec1cc3f592b · native-ff-replay'));
assert.ok(proofs.text.includes('Outcomes: proved=19, timeout=6'));
assert.ok(proofs.text.includes('Not proved (first 2 of 6):\n  QF_FF/x.smt2 · check 2 · timeout\n  QF_FF/y.smt2 · incomplete: cohort-time-limit'));
assert.equal(proofs.kind,'proofs');

assert.equal(first(keep(solverCard({source:'0123456789abcdef',version:'Z3 version 4.15.5 - 64 bit'}))),'Solver built from 0123456789ab: Z3 version 4.15.5 - 64 bit');

const green={tested:242,pending:7,counts:{ACCEPT:240,PARTIAL:2},families:[{rule:'th-lemma',shape:'a  <=\n b',pending:2,cases:[]},{rule:'rewrite',shape:'x',pending:5,cases:[]}]} as unknown as Analysis;
const g=keep(baselineCard(3,'f'.repeat(40),green));
assert.equal(first(g),'Baseline green at ffffffffffff (round 3): 242 control cases, 7 pending obligations');
assert.ok(g.text.includes('Top pending families:\n  rewrite ×5 — x\n  th-lemma ×2 — a <= b'));
const red=keep(baselineCard(4,'e'.repeat(40),green,{file:'fstar/Z3Foo.fst',line:12,name:'Z3Foo.lemma',diagnostic:'Could not prove post-condition'}));
assert.equal(first(red),'Baseline red at eeeeeeeeeeee (round 4): Could not prove post-condition');
assert.ok(red.text.includes('File: fstar/Z3Foo.fst:12\nDeclaration: Z3Foo.lemma'));

const w:Witness={id:'a'.repeat(64),cohort:'qfbv',path:'QF_BV/t.smt2',inputSha256:'b'.repeat(64),checkIndex:2,unsatOrdinal:1,ruleOrStage:'rewrite',shapeOrRepresentative:'s',representative:'(= x y)',verdict:'PARTIAL',pending:4,familyCount:3};
const s:TargetSummary={kind:'target',cohort:'qfbv',ordinal:9,seed:'pulse:x:9',attempted:40,counts:{ok:40},queryCounts:{PARTIAL:5},eligible:5,offered:[w],hooks:['Z3NnfReplay.rewrite_ok'],attempt:0};
const t=keep(targetsCard(s));
assert.equal(first(t),'qfbv #9: 1 of 5 measured checker gaps offered');
assert.ok(t.text.includes(' 1. aaaaaaaaaaaa PARTIAL · rewrite ×3 · pending 4\n    QF_BV/t.smt2 · check 2 · UNSAT #1 · sha256 bbbbbbbbbbbb\n    (= x y)'));
assert.ok(keep(targetsCard({...s,hooks:[]})).text.includes('Edit sites: none match this upstream revision'));
const history=[{node:'Checkpoint',desc:'rejected',handoff:'diag'}];
const sel=keep(selectedCard({...s,attempt:2,selected:{witness:w,hook:'Z3NnfReplay.rewrite_ok',module:'Z3NnfReplay.fst',tests:['Z3NnfReplayTests.fst'],obligation:'o',positive:'p',negative:'n'},
  last:{status:'rejected',reason:'no change',diagnostic:'',report:null}},history));
assert.equal(first(sel),'Target aaaaaaaaaaaa → ProofAuthor attempt 2: PARTIAL on QF_BV/t.smt2 check 2');
assert.ok(sel.text.includes('Goal: ACCEPT, or fewer than 4 pending and fewer than 3 of this rule/shape; all 242 control cases preserved'));
assert.ok(sel.text.includes('Previous attempt rejected: no change'));
assert.deepEqual(sel.history,history);
const r:RepairSummary={kind:'repair',file:'fstar/Z3Foo.fst',line:12,name:'Z3Foo.lemma',diagnostic:'Could not prove post-condition',attempt:1};
assert.equal(first(keep(repairCard(r))),'Repair Z3Foo.lemma → ProofAuthor attempt 1: Could not prove post-condition');
const v=keep(verdictCard('target',5,'empty','No reviewed insertion sites for this parent','c'.repeat(40),['extra row']));
assert.equal(first(v),'Round 5 empty: No reviewed insertion sites for this parent');assert.ok(v.text.endsWith('extra row'));
const e=keep(errorCard('certificates','Solver not built\nstack'));
assert.equal(e.kind,'proofs');assert.equal(first(e),'certificates error: Solver not built');
const lane=keep(laneCard('certificates','Z3 proof terms for cohort qfff #1\nPushed abc to PR #11947'));
assert.equal(lane.kind,'proofs');assert.equal(lane.text,'Z3 proof terms for cohort qfff #1\nPushed abc to PR #11947');
assert.equal(keep(laneCard('checker','Round 2: checker baseline build at ffffffffffff')).kind,'checker');
const st=keep(startedCard(7,sel));
assert.equal(first(st),'Round 7: host verifying the ProofAuthor answer');assert.equal(st.kind,'target');
assert.equal(st.text.split('\n')[1],first(sel));assert.deepEqual(st.history,history);

// Summary line stays short; whole card stays bounded.
const long=keep(card('checker',['x'.repeat(500),'y'.repeat(7000)],'spec'));
assert.equal(first(long).length,110);assert.ok(first(long).endsWith('…'));
assert.equal(long.text.length,5990+'\n[truncated]'.length);assert.ok(long.text.endsWith('\n[truncated]'));
for(const c of cards){assert.ok(isTask(c));assert.ok(first(c).length<=110);assert.ok(c.text.length<=5990+'\n[truncated]'.length);}
assert.notEqual(cards[0]!.taskId,cards[1]!.taskId);
console.log(`Factory cards: ${cards.length} cards render as Monitor tasks`);
