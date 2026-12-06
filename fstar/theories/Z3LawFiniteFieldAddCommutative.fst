module Z3LawFiniteFieldAddCommutative

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_binary_sum (p:pos) (x y:int)
  : Lemma (F.calculate p F.op_ff_add [x; y] == (x + y) % p) =
  assert (F.sum_mod p [y] == y % p);
  M.lemma_mod_plus_distr_r x y p

let lemma_ff_add_commutative
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (a:expr{D.scoped scope a /\ get_sort a == F.ff_sort p})
    (b:expr{D.scoped scope b /\ get_sort b == F.ff_sort p})
    (add:func_decl)
  : Lemma (requires F.operation_of add == Some (p, F.op_ff_add) /\
                    add.domain == [F.ff_sort p; F.ff_sort p])
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App add [a; b]) (App add [b; a]))) =
  let s = F.ff_sort p in
  let lhs = App add [a; b] in
  let rhs = App add [b; a] in
  V.lemma_sort_eq add.range s;
  assert (add.range == s);
  V.lemma_sort_eq (get_sort a) s;
  V.lemma_sort_eq (get_sort b) s;
  assert (D.scoped scope lhs /\ D.scoped scope rhs);
  let va = F.evaluate_at schema p m scope rho a in
  let vb = F.evaluate_at schema p m scope rho b in
  let sigma = S.signature schema in
  let i = F.interpretation schema p m in
  assert (V.evaluate_args sigma i scope rho [a; b] add.domain == [va; vb]);
  assert (V.evaluate_args sigma i scope rho [b; a] add.domain == [vb; va]);
  let x = m.project va in
  let y = m.project vb in
  assert (F.projections m.project [va; vb] == [x; y]);
  assert (F.projections m.project [vb; va] == [y; x]);
  F.lemma_evaluate_operation_at schema p m scope rho add [a; b] F.op_ff_add;
  F.lemma_evaluate_operation_at schema p m scope rho add [b; a] F.op_ff_add;
  lemma_binary_sum p x y;
  lemma_binary_sum p y x;
  assert (x + y == y + x);
  let vl = F.evaluate_at schema p m scope rho lhs in
  let vr = F.evaluate_at schema p m scope rho rhs in
  assert (m.project vl == m.project vr);
  m.project_reflection vl vr;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs rhs
