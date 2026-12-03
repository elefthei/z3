import assert from 'node:assert/strict';
import type { Cohort } from './discovery.ts';
import { must } from './evaluation.ts';
import { digest, oid } from './publication.ts';
import type { Paths } from './state.ts';

// Offline native integration input only. These coordinates select an observed obligation;
// they do not supply a verdict, edit grant, or a selection criterion for the live generator.
const cohort = 'qfbv' satisfies Cohort;
const path = 'regressions/smtlib-qfbv/QF_BV/sage/app8/bench_16.smt2';
const inputSha256 = 'ed61a11f75a87efea1c8daa89cb5dc70b01af1c70f9c15c7d1d125854894cf29';
const shapeOrRepresentative = 'eq(bvadd:BV32(bv:BV32,concat:BV32(bv:BV16,u2:BV8,u1:BV8),concat:BV32(bv:BV24,u0:BV8)) -> bvadd:BV32(bv:BV32,concat:BV32(bv:BV24,u0:BV8),concat:BV32(bv:BV16,u2:BV8,u1:BV8)))';
const hook = 'Z3BvAddNormalize.same_sum';

const recognizer = `private let pulse_ternary_swap (w:pos) (a b:expr) : bool =
  match a, b with
  | App _ [rule_local_h; rule_local_x; rule_local_y], App _ [rule_local_k; rule_local_v; rule_local_u] ->
    own_width a = Some w && own_width b = Some w &&
    rule_local_h = rule_local_k && rule_local_x = rule_local_u && rule_local_y = rule_local_v
  | _, _ -> false

`;

// BX.lemma_arith supplies the model's actual n-ary bvadd interpretation. Unfold the
// three-word right fold explicitly rather than imposing a commutative model axiom.
const valueLemma = String.raw`private let pulse_ternary_value (i:interpretation value) (rho:env value) (project:pos -> value -> int)
                               (w:pos) (f:func_decl) (rule_local_h rule_local_x rule_local_y:expr)
  : Lemma (requires BV.bv_model i project /\ D.scoped [] (App f [rule_local_h; rule_local_x; rule_local_y]) /\
                    own_width (App f [rule_local_h; rule_local_x; rule_local_y]) == Some w)
          (ensures get_sort (App f [rule_local_h; rule_local_x; rule_local_y]) == BV.bv_sort w /\
                   project w (eval i (App f [rule_local_h; rule_local_x; rule_local_y]) rho) ==
                   U.add_mod #w (U.to_uint_t w (project w (eval i rule_local_h rho)))
                     (U.add_mod #w (U.to_uint_t w (project w (eval i rule_local_x rho)))
                                   (U.to_uint_t w (project w (eval i rule_local_y rho)))))
  = let rule_local_hv = eval i rule_local_h rho in
    let rule_local_xv = eval i rule_local_x rho in
    let rule_local_yv = eval i rule_local_y rho in
    let rule_local_hw = U.to_uint_t w (project w rule_local_hv) in
    let rule_local_xw = U.to_uint_t w (project w rule_local_xv) in
    let rule_local_yw = U.to_uint_t w (project w rule_local_yv) in
    assert (BV.numeral (App f [rule_local_h; rule_local_x; rule_local_y]) == None);
    assert (add_width f [rule_local_h; rule_local_x; rule_local_y] == Some w);
    BX.lemma_arith i rho project f [rule_local_h; rule_local_x; rule_local_y] w BV.op_add;
    assert (eval_args i [] rho == []);
    assert (eval_args i [rule_local_y] rho == [rule_local_yv]);
    assert (eval_args i [rule_local_x; rule_local_y] rho == [rule_local_xv; rule_local_yv]);
    assert (eval_args i [rule_local_h; rule_local_x; rule_local_y] rho == [rule_local_hv; rule_local_xv; rule_local_yv]);
    lemma_words_cons w project rule_local_yv [];
    lemma_words_cons w project rule_local_xv [rule_local_yv];
    lemma_words_cons w project rule_local_hv [rule_local_xv; rule_local_yv];
    assert (BV.words w project [] == []);
    assert (BV.calculate_nary w BV.op_add [rule_local_yw] == rule_local_yw);
    lemma_nary_step w rule_local_xw [rule_local_yw];
    lemma_nary_step w rule_local_hw [rule_local_xw; rule_local_yw]

`;

const swapProof = `    if pulse_ternary_swap w a b then (
      match a, b with
      | App f [rule_local_h; rule_local_x; rule_local_y], App rule_local_g [rule_local_k; rule_local_v; rule_local_u] ->
        pulse_ternary_value i rho project w f rule_local_h rule_local_x rule_local_y;
        pulse_ternary_value i rho project w rule_local_g rule_local_k rule_local_v rule_local_u;
        let rule_local_xw = U.to_uint_t w (project w (eval i rule_local_x rho)) in
        let rule_local_yw = U.to_uint_t w (project w (eval i rule_local_y rho)) in
        assert (U.add_mod #w rule_local_xw rule_local_yw == U.add_mod #w rule_local_yw rule_local_xw);
        BV.lemma_reflect i rho project w a b
      | _, _ -> ())
    else`;

function replaceOnce(src:string, old:string, replacement:string) {
  const at = src.indexOf(old);
  assert.ok(at >= 0 && at === src.lastIndexOf(old), 'Private BV fixture does not match the captured parent');
  return src.slice(0,at) + replacement + src.slice(at+old.length);
}

export async function nativeRuleFixture(p:Paths,parent:string) {
  const module = 'fstar/Z3BvAddNormalize.fst', tests = 'fstar/Z3BvAddNormalizeTests.fst';
  const blob = (file:string) => must(['/usr/bin/git','--no-optional-locks','--no-replace-objects','-c','protocol.allow=never','cat-file','blob',`${oid(parent)}:${file}`],{cwd:p.repo,env:{GIT_NO_LAZY_FETCH:'1'}});
  const [src,controls] = await Promise.all([blob(module),blob(tests)]);
  const pred = 'let same_sum (w:pos) (a b:expr) : bool =\n  ';
  const start = src.indexOf(pred), end = src.indexOf('\n\n',start+pred.length);
  assert.ok(start >= 0 && end > start+pred.length);
  const success = src.slice(start+pred.length,end);
  let after = replaceOnce(src,pred+success,`${recognizer}${pred}((${success}) || (pulse_ternary_swap w a b))`);
  const lemmaHead = 'let lemma_equivalent (a b:expr)';
  after = replaceOnce(after,lemmaHead,valueLemma+lemmaHead);
  const width = '  = let w = Some?.v (common_width a b) in';
  const oldStart = after.indexOf(width), oldEnd = after.indexOf('\n\n',oldStart+width.length);
  assert.ok(oldStart >= 0 && oldEnd > oldStart+width.length);
  const inherited = after.slice(oldStart+width.length,oldEnd);
  after = replaceOnce(after,width+inherited,`${width}\n${swapProof}${inherited.replace(/\n/g,'\n  ')}`);
  const sum = (lastTwo:string) => `(nadd 32 [(num 32 7); ${lastTwo}])`;
  const lhs = sum('t32; u32');
  const positive = `${hook} 32 ${lhs} ${sum('u32; t32')}`;
  const negative = `not (${hook} 32 ${lhs} ${sum('t32; t32')})`;
  const control = (name:string,prop:string) => `\nlet pulse_ternary_${name} () : Lemma (${prop}) = assert_norm (${prop})\n`;
  const checkIndex = 1, unsatOrdinal = 1, ruleOrStage = 'rewrite';
  const id = digest(JSON.stringify([cohort,inputSha256,checkIndex,unsatOrdinal,ruleOrStage,shapeOrRepresentative]));
  assert.equal(id,'33ece897daa119236a2106a1017743b4c17d07bdb1dbaf9e1b96dcbb18eedd75');
  return {cohort,ordinal:3,id,path,inputSha256,checkIndex,unsatOrdinal,ruleOrStage,shapeOrRepresentative,hook,positive,negative,
    obligation:'For a closed, well-sorted ternary bvadd of the same width, swapping the two trailing operands preserves its modular sum. Dropping one and duplicating the other does not: take t32=0 and u32=1.',
    edits:[{file:module,before:src,after},{file:tests,before:controls,after:controls+control('swap_matches',positive)+control('duplicate_fails',negative)}]};
}
