module Z3LawFiniteFieldCancelUnitFromTernaryProduct

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_scale_tail (p:pos) (a x y:int)
  : Lemma (F.calculate p F.op_ff_mul [a; x; y] ==
           (a * F.calculate p F.op_ff_mul [x; y]) % p) =
  assert (F.product_mod p [a; x; y] == (a * F.product_mod p [x; y]) % p)

private let lemma_undo_scale (p:pos) (s t:int) (z:int{0 <= z /\ z < p})
  : Lemma (requires (s * t) % p == 1)
          (ensures (s * ((t * z) % p)) % p == z) =
  M.lemma_mod_mul_distr_r s (t * z) p;
  M.paren_mul_right s t z;
  M.lemma_mod_mul_distr_l (s * t) z p;
  M.small_mod z p

private let lemma_cancel_unit (p:pos) (a r:int) (b:int{0 <= b /\ b < p})
    (z:int{0 <= z /\ z < p})
  : Lemma (requires (r * a) % p == 1)
          (ensures (b == (a * z) % p) <==> (z == (r * b) % p)) =
  lemma_undo_scale p r a z;
  M.swap_mul r a;
  lemma_undo_scale p a r b

private let lemma_numeral_shape (scope:list sort) (p:pos) (f:func_decl) (k:int)
  : Lemma (requires F.numeral (App f []) == Some (p, k))
          (ensures D.scoped scope (App f []) /\ get_sort (App f []) == F.ff_sort p) =
  assert (f.domain == [] /\ f.range == F.ff_sort p)

private let lemma_field_equation
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos) (m:F.model base schema p)
    (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (y:expr{D.scoped scope y /\ get_sort y == F.ff_sort p})
  : Lemma (let e = R.mk_eq_expr x y in
           D.scoped scope e /\ get_sort e == bool_sort /\
           (F.truth_at schema p m scope rho e <==>
            m.project (F.evaluate_at schema p m scope rho x) ==
            m.project (F.evaluate_at schema p m scope rho y))) =
  V.lemma_sort_eq (get_sort x) (get_sort x);
  V.lemma_sort_eq (get_sort y) (get_sort x);
  assert (D.scoped scope (R.mk_eq_expr x y));
  m.project_reflection (F.evaluate_at schema p m scope rho x) (F.evaluate_at schema p m scope rho y);
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho x y

let lemma_ff_cancel_unit_from_ternary_product
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (a:int{0 <= a /\ a < p}) (b:int{0 <= b /\ b < p}) (r:int{0 <= r /\ r < p})
    (u:expr{D.scoped scope u /\ get_sort u == F.ff_sort p})
    (v:expr{D.scoped scope v /\ get_sort v == F.ff_sort p})
    (mul3 mul2 na nb nrb:func_decl)
  : Lemma (requires (r * a) % p == 1 /\
                    F.operation_of mul3 == Some (p, F.op_ff_mul) /\
                    F.operation_of mul2 == Some (p, F.op_ff_mul) /\
                    mul3.domain == [F.ff_sort p; F.ff_sort p; F.ff_sort p] /\
                    mul2.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App na []) == Some (p, a) /\ F.numeral (App nb []) == Some (p, b) /\
                    F.numeral (App nrb []) == Some (p, (r * b) % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (R.mk_eq_expr (App nb []) (App mul3 [App na []; u; v]))
                                   (R.mk_eq_expr (App mul2 [u; v]) (App nrb [])))) =
  let s = F.ff_sort p in
  let ca = App na [] in
  let cb = App nb [] in
  let crb = App nrb [] in
  let pair = App mul2 [u; v] in
  let triple = App mul3 [ca; u; v] in
  let lhs = R.mk_eq_expr cb triple in
  let rhs = R.mk_eq_expr pair crb in
  lemma_numeral_shape scope p na a;
  lemma_numeral_shape scope p nb b;
  lemma_numeral_shape scope p nrb ((r * b) % p);
  V.lemma_sort_eq mul2.range s;
  V.lemma_sort_eq mul3.range s;
  assert (mul2.range == s /\ mul3.range == s);
  V.lemma_sort_eq (get_sort ca) s;
  V.lemma_sort_eq (get_sort u) s;
  V.lemma_sort_eq (get_sort v) s;
  assert (D.scoped_args scope [u; v] /\ sorts_match [u; v] mul2.domain);
  assert (D.scoped scope pair /\ D.scoped scope triple);
  F.lemma_evaluate_numeral_at schema p m scope rho na a;
  F.lemma_evaluate_numeral_at schema p m scope rho nb b;
  F.lemma_evaluate_numeral_at schema p m scope rho nrb ((r * b) % p);
  let vu = F.evaluate_at schema p m scope rho u in
  let vv = F.evaluate_at schema p m scope rho v in
  let va = F.evaluate_at schema p m scope rho ca in
  let sigma = S.signature schema in
  let i = F.interpretation schema p m in
  assert (V.evaluate_args sigma i scope rho [u; v] mul2.domain == [vu; vv]);
  assert (V.evaluate_args sigma i scope rho [ca; u; v] mul3.domain == [va; vu; vv]);
  let x = m.project vu in
  let y = m.project vv in
  assert (F.projections m.project [vu; vv] == [x; y]);
  assert (F.projections m.project [va; vu; vv] == [a; x; y]);
  F.lemma_evaluate_operation_at schema p m scope rho mul2 [u; v] F.op_ff_mul;
  F.lemma_evaluate_operation_at schema p m scope rho mul3 [ca; u; v] F.op_ff_mul;
  let vp = F.evaluate_at schema p m scope rho pair in
  let z = m.project vp in
  lemma_scale_tail p a x y;
  assert (m.project (F.evaluate_at schema p m scope rho triple) == (a * z) % p);
  m.project_range vp;
  lemma_cancel_unit p a r b z;
  lemma_field_equation schema p m scope rho cb triple;
  lemma_field_equation schema p m scope rho pair crb;
  SS.lemma_boolean_iff (F.truth_at schema p m scope rho lhs) (F.truth_at schema p m scope rho rhs);
  SS.lemma_boolean_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho lhs rhs
