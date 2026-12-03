import assert from 'node:assert/strict';
import { digest } from './publication.ts';

export const alternativeRepairFile = 'fstar/Z3TypedRootTests.fst';

export function alternativeRepairEdits(source:string):string {
  assert.equal(digest(source),'880ec2ec195a7b66794b1c8733a43f4639081d789c32f18218f56d985c0f5346','Expected the verified three-file repair version of '+alternativeRepairFile);
  const start=source.indexOf('(* Compute the body at a single binding,'), next=source.indexOf('(* x + 0 and x are extensionally equal lambdas',start);
  const previous='  (lemma_plus_zero_bound_values u i scope rho);', call=source.indexOf(previous,next);
  assert.ok(start>=0 && next>start && call>next);

  const general=String.raw`private let lemma_scoped_iadd_zero_right (u:TR.uninterpreted) (i:model u) (scope:list sort)
                                         (rho:env u scope) (e:expr)
  : Lemma (requires D.scoped scope e /\ get_sort e == int_s)
          (ensures D.scoped scope (iadd e zero) /\ ev u i scope rho (iadd e zero) == ev u i scope rho e) =
  assert_norm (zero == inum 0);
  ev_inum u i scope rho 0;
  ev_iadd u i scope rho e zero;
  int_ext (ev u i scope rho (iadd e zero)) (ev u i scope rho e)

`;
  const instantiate=String.raw`  assert_norm (D.scoped (int_s :: scope) (iadd x0 zero));
  (let at_binding (v:TR.tvalue u sch int_s)
     : Lemma (ev u i (int_s :: scope) (V.extend sigma scope [int_s] [v] rho) (iadd x0 zero) == v) =
     let sc = int_s :: scope in
     let eta = V.extend sigma scope [int_s] [v] rho in
     assert_norm (D.scoped (int_s :: scope) x0 /\ get_sort x0 == int_s);
     assert_norm (V.extend sigma scope [int_s] [v] rho 0 == v);
     assert (ev u i sc eta x0 == eta 0);
     lemma_scoped_iadd_zero_right u i sc eta x0 in
   FStar.Classical.forall_intro at_binding);
  assert (forall (v:TR.tvalue u sch int_s). {:pattern (int_v #u v)}
            ev u i (int_s :: scope) (V.extend sigma scope [int_s] [v] rho) (iadd x0 zero) == v);`;
  return source.slice(0,start)+general+source.slice(next,call)+instantiate+source.slice(call+previous.length);
}
