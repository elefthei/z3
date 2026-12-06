module Z3LawFiniteFieldTransposeAdditiveConstant

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

(* Addition of c and addition of -c undo one another on residues. *)
private let lemma_transpose_residues (p:pos) (c:int)
    (x:int{0 <= x /\ x < p}) (y:int{0 <= y /\ y < p})
  : Lemma ((x == (c + y) % p) <==> (y == (((-c) % p) + x) % p)) =
  M.small_mod x p;
  M.small_mod y p;
  M.lemma_mod_plus_distr_l (-c) x p;
  M.lemma_mod_plus_distr_r (-c) (c + y) p;
  assert (((-c) + ((c + y) % p)) % p == y);
  M.lemma_mod_plus_distr_r c ((-c) + x) p;
  assert ((c + (((-c) + x) % p)) % p == x)

private let lemma_shifted_equation
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (u:expr{D.scoped scope u /\ get_sort u == F.ff_sort p})
    (v:expr{D.scoped scope v /\ get_sort v == F.ff_sort p})
    (add coeff:func_decl) (c:int)
  : Lemma (requires F.operation_of add == Some (p, F.op_ff_add) /\
                    add.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App coeff []) == Some (p, c))
          (ensures (let e = R.mk_eq_expr u (App add [App coeff []; v]) in
                    D.scoped scope e /\ get_sort e == bool_sort /\
                    (F.truth_at schema p m scope rho e <==>
                     m.project (F.evaluate_at schema p m scope rho u) ==
                     (c + m.project (F.evaluate_at schema p m scope rho v)) % p))) =
  let s = F.ff_sort p in
  let k = App coeff [] in
  let sum = App add [k; v] in
  V.lemma_sort_eq add.range s;
  assert (add.range == s);
  assert (coeff.range == s /\ coeff.domain == []);
  V.lemma_sort_eq (get_sort k) s;
  V.lemma_sort_eq (get_sort v) s;
  assert (D.scoped scope k /\ D.scoped scope sum);
  V.lemma_sort_eq (get_sort u) (get_sort u);
  V.lemma_sort_eq (get_sort sum) (get_sort u);
  assert (D.scoped scope (R.mk_eq_expr u sum));
  F.lemma_evaluate_numeral_at schema p m scope rho coeff c;
  let vk = F.evaluate_at schema p m scope rho k in
  let vv = F.evaluate_at schema p m scope rho v in
  let y = m.project vv in
  assert (V.evaluate_args (S.signature schema) (F.interpretation schema p m)
            scope rho [k; v] add.domain == [vk; vv]);
  assert (F.projections m.project [vk; vv] == [c; y]);
  F.lemma_evaluate_operation_at schema p m scope rho add [k; v] F.op_ff_add;
  m.project_range vv;
  M.small_mod y p;
  assert (F.calculate p F.op_ff_add [c; y] == (c + y) % p);
  let vs = F.evaluate_at schema p m scope rho sum in
  assert (m.project vs == (c + y) % p);
  m.project_reflection (F.evaluate_at schema p m scope rho u) vs;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho u sum

let lemma_ff_transpose_additive_constant
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (c:int{0 <= c /\ c < p})
    (u:expr{D.scoped scope u /\ get_sort u == F.ff_sort p})
    (v:expr{D.scoped scope v /\ get_sort v == F.ff_sort p})
    (add nc ni:func_decl)
  : Lemma (requires F.operation_of add == Some (p, F.op_ff_add) /\
                    add.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App nc []) == Some (p, c) /\
                    F.numeral (App ni []) == Some (p, (-c) % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (R.mk_eq_expr u (App add [App nc []; v]))
                                   (R.mk_eq_expr v (App add [App ni []; u])))) =
  let lhs = R.mk_eq_expr u (App add [App nc []; v]) in
  let rhs = R.mk_eq_expr v (App add [App ni []; u]) in
  lemma_shifted_equation schema p m scope rho u v add nc c;
  lemma_shifted_equation schema p m scope rho v u add ni ((-c) % p);
  let vu = F.evaluate_at schema p m scope rho u in
  let vv = F.evaluate_at schema p m scope rho v in
  m.project_range vu;
  m.project_range vv;
  lemma_transpose_residues p c (m.project vu) (m.project vv);
  SS.lemma_boolean_iff (F.truth_at schema p m scope rho lhs) (F.truth_at schema p m scope rho rhs);
  SS.lemma_boolean_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho lhs rhs
