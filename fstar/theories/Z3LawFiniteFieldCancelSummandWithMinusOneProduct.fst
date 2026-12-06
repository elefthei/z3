module Z3LawFiniteFieldCancelSummandWithMinusOneProduct

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_binary_sum (p:pos) (a b:int)
  : Lemma (F.calculate p F.op_ff_add [a; b] == (a + b) % p) =
  assert (F.sum_mod p [b] == b % p);
  M.lemma_mod_plus_distr_r a b p

private let lemma_cancel_residues (p:pos{2 <= p})
    (a:int{0 <= a /\ a < p}) (x:int{0 <= x /\ x < p})
  : Lemma (F.calculate p F.op_ff_add [F.calculate p F.op_ff_add [a; x];
                                      F.calculate p F.op_ff_mul [p - 1; x]] == a) =
  let sum = F.calculate p F.op_ff_add [a; x] in
  let prod = F.calculate p F.op_ff_mul [p - 1; x] in
  lemma_binary_sum p a x;
  M.small_mod 1 p;
  M.small_mod x p;
  assert (F.product_mod p [x] == x);
  M.lemma_mod_plus (-1) 1 p;
  M.small_mod (p - 1) p;
  assert ((-1) % p == p - 1);
  M.lemma_mod_mul_distr_l (-1) x p;
  assert (prod == (-x) % p);
  lemma_binary_sum p sum prod;
  M.lemma_mod_plus_distr_l (a + x) (-x) p;
  M.lemma_mod_plus_distr_r ((a + x) % p) (-x) p;
  M.small_mod a p

private let lemma_binary_projection
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos) (m:F.model base schema p)
    (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (f:func_decl) (op:decl_kind) (u:expr{D.scoped scope u}) (v:expr{D.scoped scope v})
  : Lemma (requires F.operation_of f == Some (p, op) /\
                    f.domain == [F.ff_sort p; F.ff_sort p] /\ D.scoped scope (App f [u; v]))
          (ensures m.project (F.evaluate_at schema p m scope rho (App f [u; v])) ==
                   F.calculate p op [m.project (F.evaluate_at schema p m scope rho u);
                                     m.project (F.evaluate_at schema p m scope rho v)]) =
  let vu = F.evaluate_at schema p m scope rho u in
  let vv = F.evaluate_at schema p m scope rho v in
  assert (V.evaluate_args (S.signature schema) (F.interpretation schema p m)
            scope rho [u; v] f.domain == [vu; vv]);
  assert (F.projections m.project [vu; vv] == [m.project vu; m.project vv]);
  F.lemma_evaluate_operation_at schema p m scope rho f [u; v] op

let lemma_ff_cancel_summand_with_minus_one_product
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (a:expr{D.scoped scope a /\ get_sort a == F.ff_sort p})
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (add mul coeff:func_decl)
  : Lemma (requires F.operation_of add == Some (p, F.op_ff_add) /\
                    F.operation_of mul == Some (p, F.op_ff_mul) /\
                    add.domain == [F.ff_sort p; F.ff_sort p] /\ mul.domain == add.domain /\
                    F.numeral (App coeff []) == Some (p, p - 1))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App add [App add [a; x]; App mul [App coeff []; x]]) a)) =
  let s = F.ff_sort p in
  let c = App coeff [] in
  let sum = App add [a; x] in
  let prod = App mul [c; x] in
  let lhs = App add [sum; prod] in
  V.lemma_sort_eq add.range s;
  V.lemma_sort_eq mul.range s;
  assert (add.range == s /\ mul.range == s);
  assert (coeff.range == s /\ coeff.domain == []);
  V.lemma_sort_eq (get_sort a) s;
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort c) s;
  V.lemma_sort_eq (get_sort sum) s;
  V.lemma_sort_eq (get_sort prod) s;
  assert (D.scoped scope c);
  assert (D.scoped scope sum /\ D.scoped scope prod);
  assert (D.scoped scope lhs);
  F.lemma_evaluate_numeral_at schema p m scope rho coeff (p - 1);
  lemma_binary_projection schema p m scope rho add F.op_ff_add a x;
  lemma_binary_projection schema p m scope rho mul F.op_ff_mul c x;
  lemma_binary_projection schema p m scope rho add F.op_ff_add sum prod;
  let va = F.evaluate_at schema p m scope rho a in
  let vx = F.evaluate_at schema p m scope rho x in
  m.project_range va;
  m.project_range vx;
  lemma_cancel_residues p (m.project va) (m.project vx);
  let vl = F.evaluate_at schema p m scope rho lhs in
  assert (m.project vl == m.project va);
  m.project_reflection vl va;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs a
