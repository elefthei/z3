module Z3LawFiniteFieldCancelMiddleSummandInEquality

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_cancel_residues (p:pos) (k:int)
    (u:int{0 <= u /\ u < p}) (v:int{0 <= v /\ v < p})
  : Lemma ((F.calculate p F.op_ff_add [k; u; v] == u) <==> (v == (-k) % p)) =
  M.small_mod u p;
  M.small_mod v p;
  assert (F.sum_mod p [v] == v);
  assert (F.sum_mod p [u; v] == (u + v) % p);
  M.lemma_mod_plus_distr_r k (u + v) p;
  let t = k + u in
  assert (F.calculate p F.op_ff_add [k; u; v] == (t + v) % p);
  if (t + v) % p = u then (
    M.lemma_mod_plus_distr_l (t + v) (-t) p;
    assert ((u - t) % p == v))
  else if v = (-k) % p then (
    M.lemma_mod_plus_distr_r t (-k) p;
    assert ((t + v) % p == u))

private let lemma_field_equation
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos) (m:F.model base schema p)
    (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (u:expr{D.scoped scope u /\ get_sort u == F.ff_sort p})
    (v:expr{D.scoped scope v /\ get_sort v == F.ff_sort p})
  : Lemma (let e = R.mk_eq_expr u v in
           D.scoped scope e /\ get_sort e == bool_sort /\
           (F.truth_at schema p m scope rho e <==>
            m.project (F.evaluate_at schema p m scope rho u) ==
            m.project (F.evaluate_at schema p m scope rho v))) =
  V.lemma_sort_eq (get_sort u) (get_sort u);
  V.lemma_sort_eq (get_sort v) (get_sort u);
  assert (D.scoped scope (R.mk_eq_expr u v));
  m.project_reflection (F.evaluate_at schema p m scope rho u) (F.evaluate_at schema p m scope rho v);
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho u v

let lemma_ff_cancel_middle_summand_in_equality
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (k:int{0 <= k /\ k < p})
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (y:expr{D.scoped scope y /\ get_sort y == F.ff_sort p})
    (add nk ni:func_decl)
  : Lemma (requires F.operation_of add == Some (p, F.op_ff_add) /\
                    add.domain == [F.ff_sort p; F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App nk []) == Some (p, k) /\
                    F.numeral (App ni []) == Some (p, (-k) % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (R.mk_eq_expr (App add [App nk []; x; y]) x)
                                   (R.mk_eq_expr y (App ni [])))) =
  let s = F.ff_sort p in
  let c = App nk [] in
  let inv = App ni [] in
  let sum = App add [c; x; y] in
  let lhs = R.mk_eq_expr sum x in
  let rhs = R.mk_eq_expr y inv in
  V.lemma_sort_eq add.range s;
  assert (add.range == s);
  assert (nk.range == s /\ nk.domain == []);
  assert (ni.range == s /\ ni.domain == []);
  V.lemma_sort_eq (get_sort c) s;
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort y) s;
  assert (D.scoped scope c /\ D.scoped scope inv);
  assert (D.scoped_args scope [x; y] /\ sorts_match [x; y] [s; s]);
  assert (D.scoped scope sum);
  F.lemma_evaluate_numeral_at schema p m scope rho nk k;
  F.lemma_evaluate_numeral_at schema p m scope rho ni ((-k) % p);
  let vc = F.evaluate_at schema p m scope rho c in
  let vx = F.evaluate_at schema p m scope rho x in
  let vy = F.evaluate_at schema p m scope rho y in
  let u = m.project vx in
  let v = m.project vy in
  let sigma = S.signature schema in
  let i = F.interpretation schema p m in
  assert (V.evaluate_args sigma i scope rho [x; y] [s; s] == [vx; vy]);
  assert (V.evaluate_args sigma i scope rho [c; x; y] add.domain == [vc; vx; vy]);
  assert (F.projections m.project [vc; vx; vy] == [k; u; v]);
  F.lemma_evaluate_operation_at schema p m scope rho add [c; x; y] F.op_ff_add;
  m.project_range vx;
  m.project_range vy;
  lemma_cancel_residues p k u v;
  lemma_field_equation schema p m scope rho sum x;
  lemma_field_equation schema p m scope rho y inv;
  SS.lemma_boolean_iff (F.truth_at schema p m scope rho lhs) (F.truth_at schema p m scope rho rhs);
  SS.lemma_boolean_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho lhs rhs
