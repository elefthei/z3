module Z3LawFiniteFieldAddZeroRight

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_calculate_add_zero_right (p:pos) (a:int{0 <= a /\ a < p})
  : Lemma (F.calculate p F.op_ff_add [a; 0] == a) =
  M.small_mod 0 p;
  assert (F.sum_mod p [0] == 0);
  M.small_mod a p

let lemma_ff_add_zero_right
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (add zero:func_decl)
  : Lemma (requires F.operation_of add == Some (p, F.op_ff_add) /\
                    add.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App zero []) == Some (p, 0))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App add [x; App zero []]) x)) =
  let s = F.ff_sort p in
  let z = App zero [] in
  let lhs = App add [x; z] in
  V.lemma_sort_eq add.range s;
  assert (add.range == s);
  assert (zero.range == s /\ zero.domain == []);
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort z) s;
  assert (D.scoped scope z);
  assert (D.scoped scope lhs);
  let vx = F.evaluate_at schema p m scope rho x in
  let vz = F.evaluate_at schema p m scope rho z in
  let vl = F.evaluate_at schema p m scope rho lhs in
  F.lemma_evaluate_numeral_at schema p m scope rho zero 0;
  assert (V.evaluate_args (S.signature schema) (F.interpretation schema p m)
            scope rho [x; z] add.domain == [vx; vz]);
  assert (F.projections m.project [vx; vz] == [m.project vx; 0]);
  F.lemma_evaluate_operation_at schema p m scope rho add [x; z] F.op_ff_add;
  m.project_range vx;
  lemma_calculate_add_zero_right p (m.project vx);
  assert (m.project vl == m.project vx);
  m.project_reflection vl vx;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs x
