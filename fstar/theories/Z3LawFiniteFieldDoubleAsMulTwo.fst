module Z3LawFiniteFieldDoubleAsMulTwo

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_calculate_double (p:pos{2 <= p}) (v:int{0 <= v /\ v < p})
  : Lemma (F.calculate p F.op_ff_add [v; v] ==
           F.calculate p F.op_ff_mul [2 % p; v]) =
  M.small_mod v p;
  M.small_mod 1 p;
  assert (F.sum_mod p [v] == v /\ F.product_mod p [v] == v);
  M.lemma_mod_mul_distr_l 2 v p;
  assert (v + v == 2 * v)

let lemma_ff_double_as_mul_two
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (add mul coeff:func_decl)
  : Lemma (requires F.operation_of add == Some (p, F.op_ff_add) /\
                    F.operation_of mul == Some (p, F.op_ff_mul) /\
                    add.domain == [F.ff_sort p; F.ff_sort p] /\
                    mul.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App coeff []) == Some (p, 2 % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App add [x; x]) (App mul [App coeff []; x]))) =
  let s = F.ff_sort p in
  let c = App coeff [] in
  let lhs = App add [x; x] in
  let rhs = App mul [c; x] in
  V.lemma_sort_eq add.range s;
  assert (add.range == s);
  V.lemma_sort_eq mul.range s;
  assert (mul.range == s);
  assert (coeff.domain == [] /\ coeff.range == s);
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort c) s;
  assert (D.scoped scope c);
  assert (D.scoped scope lhs /\ D.scoped scope rhs);
  F.lemma_evaluate_numeral_at schema p m scope rho coeff (2 % p);
  let vx = F.evaluate_at schema p m scope rho x in
  let vc = F.evaluate_at schema p m scope rho c in
  let v = m.project vx in
  let sigma = S.signature schema in
  let i = F.interpretation schema p m in
  assert (V.evaluate_args sigma i scope rho [x; x] add.domain == [vx; vx]);
  assert (V.evaluate_args sigma i scope rho [c; x] mul.domain == [vc; vx]);
  assert (F.projections m.project [vx; vx] == [v; v]);
  assert (F.projections m.project [vc; vx] == [2 % p; v]);
  F.lemma_evaluate_operation_at schema p m scope rho add [x; x] F.op_ff_add;
  F.lemma_evaluate_operation_at schema p m scope rho mul [c; x] F.op_ff_mul;
  m.project_range vx;
  lemma_calculate_double p v;
  let vl = F.evaluate_at schema p m scope rho lhs in
  let vr = F.evaluate_at schema p m scope rho rhs in
  assert (m.project vl == m.project vr);
  m.project_reflection vl vr;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs rhs
