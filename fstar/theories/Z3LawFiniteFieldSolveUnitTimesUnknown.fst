module Z3LawFiniteFieldSolveUnitTimesUnknown

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_undo_scale (p:pos) (s t:int) (z:int{0 <= z /\ z < p})
  : Lemma (requires (s * t) % p == 1)
          (ensures (s * ((t * z) % p)) % p == z) =
  M.lemma_mod_mul_distr_r s (t * z) p;
  M.paren_mul_right s t z;
  M.lemma_mod_mul_distr_l (s * t) z p;
  M.small_mod z p

private let lemma_solve_residues (p:pos{2 <= p}) (a r:int)
    (b:int{0 <= b /\ b < p}) (z:int{0 <= z /\ z < p})
  : Lemma (requires (r * a) % p == 1)
          (ensures (b == F.calculate p F.op_ff_mul [a; z]) <==> (z == (r * b) % p)) =
  M.small_mod 1 p;
  M.small_mod z p;
  assert (F.product_mod p [z] == z);
  assert (F.calculate p F.op_ff_mul [a; z] == (a * z) % p);
  lemma_undo_scale p r a z;
  M.swap_mul r a;
  lemma_undo_scale p a r b

private let lemma_numeral_shape (scope:list sort) (p:pos) (f:func_decl) (n:int)
  : Lemma (requires F.numeral (App f []) == Some (p, n))
          (ensures D.scoped scope (App f []) /\ get_sort (App f []) == F.ff_sort p) =
  assert (f.domain == [] /\ f.range == F.ff_sort p)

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

let lemma_ff_solve_unit_times_unknown
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (a:int{0 <= a /\ a < p}) (b:int{0 <= b /\ b < p}) (r:int{0 <= r /\ r < p})
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (mul na nb nrb:func_decl)
  : Lemma (requires (r * a) % p == 1 /\
                    F.operation_of mul == Some (p, F.op_ff_mul) /\
                    mul.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App na []) == Some (p, a) /\ F.numeral (App nb []) == Some (p, b) /\
                    F.numeral (App nrb []) == Some (p, (r * b) % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (R.mk_eq_expr (App nb []) (App mul [App na []; x]))
                                   (R.mk_eq_expr x (App nrb [])))) =
  let s = F.ff_sort p in
  let ca = App na [] in
  let cb = App nb [] in
  let sol = App nrb [] in
  let prod = App mul [ca; x] in
  let lhs = R.mk_eq_expr cb prod in
  let rhs = R.mk_eq_expr x sol in
  lemma_numeral_shape scope p na a;
  lemma_numeral_shape scope p nb b;
  lemma_numeral_shape scope p nrb ((r * b) % p);
  V.lemma_sort_eq mul.range s;
  assert (mul.range == s);
  V.lemma_sort_eq (get_sort ca) s;
  V.lemma_sort_eq (get_sort x) s;
  assert (D.scoped scope prod);
  F.lemma_evaluate_numeral_at schema p m scope rho na a;
  F.lemma_evaluate_numeral_at schema p m scope rho nb b;
  F.lemma_evaluate_numeral_at schema p m scope rho nrb ((r * b) % p);
  let va = F.evaluate_at schema p m scope rho ca in
  let vx = F.evaluate_at schema p m scope rho x in
  let z = m.project vx in
  assert (V.evaluate_args (S.signature schema) (F.interpretation schema p m)
            scope rho [ca; x] mul.domain == [va; vx]);
  assert (F.projections m.project [va; vx] == [a; z]);
  F.lemma_evaluate_operation_at schema p m scope rho mul [ca; x] F.op_ff_mul;
  m.project_range vx;
  lemma_solve_residues p a r b z;
  lemma_field_equation schema p m scope rho cb prod;
  lemma_field_equation schema p m scope rho x sol;
  SS.lemma_boolean_iff (F.truth_at schema p m scope rho lhs) (F.truth_at schema p m scope rho rhs);
  SS.lemma_boolean_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho lhs rhs
