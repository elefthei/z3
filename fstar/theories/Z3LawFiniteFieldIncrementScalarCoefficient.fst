module Z3LawFiniteFieldIncrementScalarCoefficient

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_increment_residue (p:pos{2 <= p}) (c:int) (v:int{0 <= v /\ v < p})
  : Lemma (F.calculate p F.op_ff_add [F.calculate p F.op_ff_mul [c; v]; v] ==
           F.calculate p F.op_ff_mul [(c + 1) % p; v]) =
  M.small_mod 1 p;
  M.small_mod v p;
  assert (F.product_mod p [v] == v /\ F.sum_mod p [v] == v);
  assert (F.calculate p F.op_ff_mul [c; v] == (c * v) % p);
  M.lemma_mod_plus_distr_l (c * v) v p;
  M.distributivity_add_left c 1 v;
  assert (c * v + v == (c + 1) * v);
  M.lemma_mod_mul_distr_l (c + 1) v p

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

let lemma_ff_increment_scalar_coefficient
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (c:int{0 <= c /\ c < p}) (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (add mul coeff next_coeff:func_decl)
  : Lemma (requires F.operation_of add == Some (p, F.op_ff_add) /\
                    F.operation_of mul == Some (p, F.op_ff_mul) /\
                    add.domain == [F.ff_sort p; F.ff_sort p] /\ mul.domain == add.domain /\
                    F.numeral (App coeff []) == Some (p, c) /\
                    F.numeral (App next_coeff []) == Some (p, (c + 1) % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App add [App mul [App coeff []; x]; x])
                                   (App mul [App next_coeff []; x]))) =
  let s = F.ff_sort p in
  let k = App coeff [] in
  let k' = App next_coeff [] in
  let prod = App mul [k; x] in
  let lhs = App add [prod; x] in
  let rhs = App mul [k'; x] in
  V.lemma_sort_eq add.range s;
  V.lemma_sort_eq mul.range s;
  assert (add.range == s /\ mul.range == s);
  assert (coeff.range == s /\ coeff.domain == []);
  assert (next_coeff.range == s /\ next_coeff.domain == []);
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort k) s;
  V.lemma_sort_eq (get_sort k') s;
  V.lemma_sort_eq (get_sort prod) s;
  assert (D.scoped scope k /\ D.scoped scope k');
  assert (D.scoped scope prod);
  assert (D.scoped scope lhs /\ D.scoped scope rhs);
  F.lemma_evaluate_numeral_at schema p m scope rho coeff c;
  F.lemma_evaluate_numeral_at schema p m scope rho next_coeff ((c + 1) % p);
  lemma_binary_projection schema p m scope rho mul F.op_ff_mul k x;
  lemma_binary_projection schema p m scope rho add F.op_ff_add prod x;
  lemma_binary_projection schema p m scope rho mul F.op_ff_mul k' x;
  let vx = F.evaluate_at schema p m scope rho x in
  m.project_range vx;
  lemma_increment_residue p c (m.project vx);
  let vl = F.evaluate_at schema p m scope rho lhs in
  let vr = F.evaluate_at schema p m scope rho rhs in
  assert (m.project vl == m.project vr);
  m.project_reflection vl vr;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs rhs
