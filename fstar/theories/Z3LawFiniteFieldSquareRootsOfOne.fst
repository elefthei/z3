module Z3LawFiniteFieldSquareRootsOfOne

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module BR = Z3SortedBooleanRewrite
module X = Z3BooleanRewriteSyntax
module M = FStar.Math.Lemmas

let prime_modulus (p:pos) : prop =
  2 <= p /\ (forall (d:pos). p % d == 0 ==> (d == 1 \/ d == p))

(* Euclidean descent: if u*z and v*z vanish modulo p, then so does
   (u % v)*z. At termination we obtain a positive common divisor of u
   and v which still annihilates z. *)
private let rec common_annihilator (p:pos) (z:int)
    (u:pos{(u * z) % p == 0}) (v:nat{(v * z) % p == 0})
  : Tot (d:pos{u % d == 0 /\ v % d == 0 /\ (d * z) % p == 0}) (decreases v) =
  if v = 0 then (
    M.cancel_mul_mod 1 u;
    M.small_mod 0 u;
    u)
  else (
    let q = u / v in
    let r = u % v in
    M.lemma_mod_lt u v;
    M.euclidean_division_definition u v;
    M.swap_mul q v;
    assert (u == q * v + r);
    F.lemma_zero_product p q (v * z);
    M.paren_mul_right q v z;
    F.lemma_same_mod_diff p (u * z) ((q * v) * z);
    M.distributivity_sub_left u (q * v) z;
    assert ((r * z) % p == 0);
    let d = common_annihilator p z v r in
    F.lemma_zero_product d q v;
    F.lemma_zero_sum d (q * v) r;
    d)

private let lemma_prime_cancel (p:pos{prime_modulus p}) (u:pos{u < p}) (z:int)
  : Lemma (requires (u * z) % p == 0) (ensures z % p == 0) =
  M.cancel_mul_mod z p;
  M.swap_mul p z;
  let d = common_annihilator p z p u in
  assert (p % d == 0 /\ u % d == 0 /\ (d * z) % p == 0);
  assert (d == 1 \/ d == p);
  M.small_mod u p;
  assert (d == 1)

private let lemma_root_residue (p:pos{prime_modulus p}) (v:int{0 <= v /\ v < p})
  : Lemma (requires (v * v) % p == 1) (ensures v == 1 \/ v == p - 1) =
  if v = 0 then M.small_mod 0 p
  else if v = 1 || v = p - 1 then ()
  else (
    assert (1 < v /\ v + 1 < p);
    M.distributivity_sub_left v 1 (v + 1);
    M.distributivity_add_right v v 1;
    assert ((v - 1) * (v + 1) == v * v - 1);
    M.small_mod 1 p;
    F.lemma_same_mod_diff p (v * v) 1;
    lemma_prime_cancel p (v - 1) (v + 1);
    M.small_mod (v + 1) p)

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

let lemma_ff_square_roots_of_one
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{prime_modulus p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (y:expr{D.scoped scope y /\ get_sort y == F.ff_sort p}) (mul one minus_one:func_decl)
  : Lemma (requires F.operation_of mul == Some (p, F.op_ff_mul) /\
                    mul.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App one []) == Some (p, 1) /\
                    F.numeral (App minus_one []) == Some (p, p - 1))
          (ensures (let args = [R.mk_not_expr (R.mk_eq_expr (App one []) (App mul [y; y]));
                                R.mk_eq_expr y (App one []); R.mk_eq_expr y (App minus_one [])] in
                    F.truth_at schema p m scope rho (App (R.or_decl args) args))) =
  let s = F.ff_sort p in
  let unit_expr = App one [] in
  let neg_unit = App minus_one [] in
  let square = App mul [y; y] in
  let premise = R.mk_eq_expr unit_expr square in
  let pos_root = R.mk_eq_expr y unit_expr in
  let neg_root = R.mk_eq_expr y neg_unit in
  let args = [R.mk_not_expr premise; pos_root; neg_root] in
  V.lemma_sort_eq mul.range s;
  assert (mul.range == s);
  assert (one.range == s /\ one.domain == []);
  assert (minus_one.range == s /\ minus_one.domain == []);
  V.lemma_sort_eq (get_sort y) s;
  assert (D.scoped scope square /\ D.scoped scope unit_expr /\ D.scoped scope neg_unit);
  F.lemma_evaluate_numeral_at schema p m scope rho one 1;
  F.lemma_evaluate_numeral_at schema p m scope rho minus_one (p - 1);
  let vy = F.evaluate_at schema p m scope rho y in
  let v = m.project vy in
  m.project_range vy;
  assert (V.evaluate_args (S.signature schema) (F.interpretation schema p m)
            scope rho [y; y] mul.domain == [vy; vy]);
  assert (F.projections m.project [vy; vy] == [v; v]);
  F.lemma_evaluate_operation_at schema p m scope rho mul [y; y] F.op_ff_mul;
  M.small_mod 1 p;
  M.small_mod v p;
  assert (F.product_mod p [v] == v);
  assert (m.project (F.evaluate_at schema p m scope rho square) == (v * v) % p);
  lemma_field_equation schema p m scope rho unit_expr square;
  lemma_field_equation schema p m scope rho y unit_expr;
  lemma_field_equation schema p m scope rho y neg_unit;
  let other = F.override schema p m in
  BR.lemma_not_at schema m.booleans m.scalar_model other scope rho premise;
  assert (D.scoped_args scope args /\ X.boolean_args args);
  BR.lemma_connective_at schema m.booleans m.scalar_model other scope rho X.Disjunction args;
  if F.truth_at schema p m scope rho premise then lemma_root_residue p v
