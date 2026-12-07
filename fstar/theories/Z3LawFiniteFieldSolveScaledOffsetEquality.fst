module Z3LawFiniteFieldSolveScaledOffsetEquality

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

(* Translate both sides of a congruence by the same summand. *)
private let lemma_translate (p:pos) (s t e:int)
  : Lemma (((s + e) % p == (t + e) % p) <==> (s % p == t % p)) =
  if (s + e) % p = (t + e) % p then
    F.lemma_add_cong p (s + e) (-e) (t + e) (-e)
  else if s % p = t % p then
    F.lemma_add_cong p s e t e

private let lemma_undo_scale (p:pos) (s t:int) (z:int{0 <= z /\ z < p})
  : Lemma (requires (s * t) % p == 1)
          (ensures (s * ((t * z) % p)) % p == z) =
  M.lemma_mod_mul_distr_r s (t * z) p;
  M.paren_mul_right s t z;
  M.lemma_mod_mul_distr_l (s * t) z p;
  M.small_mod z p

private let lemma_solve_residues (p:pos) (a b c r:int) (v:int{0 <= v /\ v < p})
  : Lemma (requires (r * (c - a)) % p == 1)
          (ensures ((a * (b + v)) % p == (c * v) % p) <==> (v == (r * a * b) % p)) =
  let d = c - a in
  let target = (a * b) % p in
  M.distributivity_add_right a b v;
  M.distributivity_sub_left c a v;
  assert (c * v == d * v + a * v);
  lemma_translate p (a * b) (d * v) (a * v);
  assert (((a * (b + v)) % p == (c * v) % p) <==> (target == (d * v) % p));
  (* The inverse is for d, not for v. *)
  lemma_undo_scale p r d v;
  M.swap_mul r d;
  assert (0 <= target /\ target < p);
  lemma_undo_scale p d r target;
  assert ((target == (d * v) % p) <==> (v == (r * target) % p));
  M.lemma_mod_mul_distr_r r (a * b) p;
  M.paren_mul_right r a b

private let lemma_calculate_sides (p:pos{2 <= p}) (a b c:int) (v:int{0 <= v /\ v < p})
  : Lemma (F.calculate p F.op_ff_mul [a; F.calculate p F.op_ff_add [b; v]] == (a * (b + v)) % p /\
           F.calculate p F.op_ff_mul [c; v] == (c * v) % p) =
  M.small_mod 1 p;
  M.small_mod v p;
  assert (F.sum_mod p [v] == v /\ F.product_mod p [v] == v);
  let t = (b + v) % p in
  assert (F.calculate p F.op_ff_add [b; v] == t);
  M.lemma_mod_twice (b + v) p;
  assert (F.product_mod p [t] == t);
  M.lemma_mod_mul_distr_r a (b + v) p

private let lemma_numeral_shape (scope:list sort) (p:pos) (f:func_decl) (n:int)
  : Lemma (requires F.numeral (App f []) == Some (p, n))
          (ensures D.scoped scope (App f []) /\ get_sort (App f []) == F.ff_sort p) =
  assert (f.domain == [] /\ f.range == F.ff_sort p)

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

let lemma_ff_solve_scaled_offset_equality
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (a:int{0 <= a /\ a < p}) (b:int{0 <= b /\ b < p})
    (c:int{0 <= c /\ c < p}) (r:int{0 <= r /\ r < p})
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (add mul na nb nc solution:func_decl)
  : Lemma (requires (r * (c - a)) % p == 1 /\
                    F.operation_of add == Some (p, F.op_ff_add) /\
                    F.operation_of mul == Some (p, F.op_ff_mul) /\
                    add.domain == [F.ff_sort p; F.ff_sort p] /\ mul.domain == add.domain /\
                    F.numeral (App na []) == Some (p, a) /\ F.numeral (App nb []) == Some (p, b) /\
                    F.numeral (App nc []) == Some (p, c) /\
                    F.numeral (App solution []) == Some (p, (r * a * b) % p))
          (ensures (let shifted = App add [App nb []; x] in
                    F.truth_at schema p m scope rho
                      (R.mk_eq_expr (R.mk_eq_expr (App mul [App na []; shifted]) (App mul [App nc []; x]))
                                    (R.mk_eq_expr x (App solution []))))) =
  let s = F.ff_sort p in
  let shifted = App add [App nb []; x] in
  let left = App mul [App na []; shifted] in
  let right = App mul [App nc []; x] in
  let sol = App solution [] in
  let lhs = R.mk_eq_expr left right in
  let rhs = R.mk_eq_expr x sol in
  let root = (r * a * b) % p in
  lemma_numeral_shape scope p na a;
  lemma_numeral_shape scope p nb b;
  lemma_numeral_shape scope p nc c;
  lemma_numeral_shape scope p solution root;
  V.lemma_sort_eq add.range s;
  V.lemma_sort_eq mul.range s;
  assert (add.range == s /\ mul.range == s);
  V.lemma_sort_eq (get_sort (App nb [])) s;
  V.lemma_sort_eq (get_sort x) s;
  assert (D.scoped scope shifted);
  V.lemma_sort_eq (get_sort (App na [])) s;
  V.lemma_sort_eq (get_sort shifted) s;
  V.lemma_sort_eq (get_sort (App nc [])) s;
  assert (D.scoped scope left /\ D.scoped scope right);
  F.lemma_evaluate_numeral_at schema p m scope rho na a;
  F.lemma_evaluate_numeral_at schema p m scope rho nb b;
  F.lemma_evaluate_numeral_at schema p m scope rho nc c;
  F.lemma_evaluate_numeral_at schema p m scope rho solution root;
  lemma_binary_projection schema p m scope rho add F.op_ff_add (App nb []) x;
  lemma_binary_projection schema p m scope rho mul F.op_ff_mul (App na []) shifted;
  lemma_binary_projection schema p m scope rho mul F.op_ff_mul (App nc []) x;
  let vx = F.evaluate_at schema p m scope rho x in
  let v = m.project vx in
  m.project_range vx;
  lemma_calculate_sides p a b c v;
  assert (m.project (F.evaluate_at schema p m scope rho left) == (a * (b + v)) % p);
  assert (m.project (F.evaluate_at schema p m scope rho right) == (c * v) % p);
  lemma_solve_residues p a b c r v;
  lemma_field_equation schema p m scope rho left right;
  lemma_field_equation schema p m scope rho x sol;
  SS.lemma_boolean_iff (F.truth_at schema p m scope rho lhs) (F.truth_at schema p m scope rho rhs);
  SS.lemma_boolean_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho lhs rhs
