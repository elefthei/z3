module Z3LawFiniteFieldSolveAffineFixedPoint

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_affine_value (p:pos{2 <= p}) (a b:int) (v:int{0 <= v /\ v < p})
  : Lemma (F.calculate p F.op_ff_add [b; F.calculate p F.op_ff_mul [a; v]] ==
           (b + a * v) % p) =
  M.small_mod 1 p;
  M.small_mod v p;
  assert (F.product_mod p [v] == v);
  let t = (a * v) % p in
  assert (F.calculate p F.op_ff_mul [a; v] == t);
  M.lemma_mod_twice (a * v) p;
  assert (F.sum_mod p [t] == t);
  M.lemma_mod_plus_distr_r b (a * v) p

(* Move a*v across the equality, keeping b and v in canonical form. *)
private let lemma_collect (p:pos) (a:int) (b:int{0 <= b /\ b < p}) (v:int{0 <= v /\ v < p})
  : Lemma (((b + a * v) % p == v) <==> (((1 - a) * v) % p == b)) =
  let t = a * v in
  let d = 1 - a in
  M.distributivity_sub_left 1 a v;
  assert (d * v == v - t);
  M.small_mod b p;
  M.small_mod v p;
  M.lemma_mod_plus_distr_l (b + t) (-t) p;
  assert ((((b + t) % p) - t) % p == b);
  M.lemma_mod_plus_distr_l (d * v) t p;
  assert ((((d * v) % p) + t) % p == v)

(* Multiplication by r undoes multiplication by d exactly when the
   supplied product reduces to one; no division in FF(p) is needed. *)
private let lemma_undo_scale (p:pos) (r d:int) (v:int{0 <= v /\ v < p})
  : Lemma (requires (r * d) % p == 1)
          (ensures (r * ((d * v) % p)) % p == v) =
  M.paren_mul_right r d v;
  M.lemma_mod_mul_distr_r r (d * v) p;
  M.lemma_mod_mul_distr_l (r * d) v p;
  M.small_mod v p

private let lemma_fixed_residues (p:pos{2 <= p}) (a:int) (b:int{0 <= b /\ b < p})
    (r:int) (v:int{0 <= v /\ v < p})
  : Lemma (requires (r * (1 - a)) % p == 1)
          (ensures ((b + a * v) % p == v) <==> (v == (r * b) % p)) =
  let d = 1 - a in
  lemma_collect p a b v;
  lemma_undo_scale p r d v;
  M.swap_mul r d;
  lemma_undo_scale p d r b;
  assert (((d * v) % p == b) <==> (v == (r * b) % p))

private let lemma_numeral_shape (scope:list sort) (p:pos) (f:func_decl) (k:int)
  : Lemma (requires F.numeral (App f []) == Some (p, k))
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

let lemma_ff_solve_affine_fixed_point
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (a:int{0 <= a /\ a < p}) (b:int{0 <= b /\ b < p}) (r:int{0 <= r /\ r < p})
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (add mul na nb solution:func_decl)
  : Lemma (requires (r * (1 - a)) % p == 1 /\
                    F.operation_of add == Some (p, F.op_ff_add) /\
                    F.operation_of mul == Some (p, F.op_ff_mul) /\
                    add.domain == [F.ff_sort p; F.ff_sort p] /\ mul.domain == add.domain /\
                    F.numeral (App na []) == Some (p, a) /\ F.numeral (App nb []) == Some (p, b) /\
                    F.numeral (App solution []) == Some (p, (r * b) % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (R.mk_eq_expr (App add [App nb []; App mul [App na []; x]]) x)
                                   (R.mk_eq_expr x (App solution [])))) =
  let s = F.ff_sort p in
  let prod = App mul [App na []; x] in
  let affine = App add [App nb []; prod] in
  let sol = App solution [] in
  let root = (r * b) % p in
  let lhs = R.mk_eq_expr affine x in
  let rhs = R.mk_eq_expr x sol in
  lemma_numeral_shape scope p na a;
  lemma_numeral_shape scope p nb b;
  lemma_numeral_shape scope p solution root;
  V.lemma_sort_eq mul.range s;
  V.lemma_sort_eq add.range s;
  assert (mul.range == s /\ add.range == s);
  V.lemma_sort_eq (get_sort (App na [])) s;
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort (App nb [])) s;
  V.lemma_sort_eq (get_sort prod) s;
  assert (D.scoped scope prod);
  assert (D.scoped scope affine);
  F.lemma_evaluate_numeral_at schema p m scope rho na a;
  F.lemma_evaluate_numeral_at schema p m scope rho nb b;
  F.lemma_evaluate_numeral_at schema p m scope rho solution root;
  lemma_binary_projection schema p m scope rho mul F.op_ff_mul (App na []) x;
  lemma_binary_projection schema p m scope rho add F.op_ff_add (App nb []) prod;
  let vx = F.evaluate_at schema p m scope rho x in
  let v = m.project vx in
  m.project_range vx;
  lemma_affine_value p a b v;
  assert (m.project (F.evaluate_at schema p m scope rho affine) == (b + a * v) % p);
  lemma_field_equation schema p m scope rho affine x;
  lemma_field_equation schema p m scope rho x sol;
  lemma_fixed_residues p a b r v;
  SS.lemma_boolean_iff (F.truth_at schema p m scope rho lhs) (F.truth_at schema p m scope rho rhs);
  SS.lemma_boolean_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho lhs rhs
