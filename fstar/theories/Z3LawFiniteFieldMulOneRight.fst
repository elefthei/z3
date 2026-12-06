module Z3LawFiniteFieldMulOneRight

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_calculate_mul_one_right (p:pos{2 <= p}) (a:int{0 <= a /\ a < p})
  : Lemma (F.calculate p F.op_ff_mul [a; 1] == a) =
  M.small_mod 1 p;
  assert (F.product_mod p [1] == 1);
  M.small_mod a p

let lemma_ff_mul_one_right
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (mul one:func_decl)
  : Lemma (requires F.operation_of mul == Some (p, F.op_ff_mul) /\
                    mul.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App one []) == Some (p, 1))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App mul [x; App one []]) x)) =
  let s = F.ff_sort p in
  let unit_expr = App one [] in
  let lhs = App mul [x; unit_expr] in
  V.lemma_sort_eq mul.range s;
  assert (mul.range == s);
  assert (one.range == s /\ one.domain == []);
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort unit_expr) s;
  assert (D.scoped scope unit_expr);
  assert (D.scoped scope lhs);
  let vx = F.evaluate_at schema p m scope rho x in
  let vu = F.evaluate_at schema p m scope rho unit_expr in
  F.lemma_evaluate_numeral_at schema p m scope rho one 1;
  assert (V.evaluate_args (S.signature schema) (F.interpretation schema p m)
            scope rho [x; unit_expr] mul.domain == [vx; vu]);
  assert (F.projections m.project [vx; vu] == [m.project vx; 1]);
  F.lemma_evaluate_operation_at schema p m scope rho mul [x; unit_expr] F.op_ff_mul;
  m.project_range vx;
  lemma_calculate_mul_one_right p (m.project vx);
  let vl = F.evaluate_at schema p m scope rho lhs in
  assert (m.project vl == m.project vx);
  m.project_reflection vl vx;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs x
