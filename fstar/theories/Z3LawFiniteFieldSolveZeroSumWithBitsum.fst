module Z3LawFiniteFieldSolveZeroSumWithBitsum

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_calculate_sides (p:pos{2 <= p}) (u:int{0 <= u /\ u < p}) (v:int)
  : Lemma (F.calculate p F.op_ff_add [u; F.calculate p F.op_ff_bitsum [v; u]] == (3 * u + v) % p /\
           F.calculate p F.op_ff_mul [(-3) % p; u] == (-(3 * u)) % p) =
  let t = F.calculate p F.op_ff_bitsum [v; u] in
  assert (F.bitsum_mod p 2 [u] == (2 * u) % p);
  M.lemma_mod_plus_distr_r v (2 * u) p;
  assert (t == (v + 2 * u) % p);
  M.lemma_mod_twice (v + 2 * u) p;
  assert (F.sum_mod p [t] == t);
  M.lemma_mod_plus_distr_r u (v + 2 * u) p;
  assert (F.calculate p F.op_ff_add [u; t] == (3 * u + v) % p);
  M.small_mod 1 p;
  M.small_mod u p;
  assert (F.product_mod p [u] == u);
  M.lemma_mod_mul_distr_l (-3) u p

private let lemma_solve_zero (p:pos) (t:int) (v:int{0 <= v /\ v < p})
  : Lemma (((t + v) % p == 0) <==> (v == (-t) % p)) =
  M.small_mod v p;
  M.lemma_mod_plus_distr_l (t + v) (-t) p;
  assert ((((t + v) % p) - t) % p == v);
  M.small_mod 0 p;
  M.lemma_mod_plus_distr_r t (-t) p;
  assert ((t + ((-t) % p)) % p == 0)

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

let lemma_ff_solve_zero_sum_with_bitsum
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (x:expr{D.scoped scope x /\ get_sort x == F.ff_sort p})
    (y:expr{D.scoped scope y /\ get_sort y == F.ff_sort p})
    (add bitsum mul zero coeff:func_decl)
  : Lemma (requires F.operation_of add == Some (p, F.op_ff_add) /\
                    F.operation_of bitsum == Some (p, F.op_ff_bitsum) /\
                    F.operation_of mul == Some (p, F.op_ff_mul) /\
                    add.domain == [F.ff_sort p; F.ff_sort p] /\
                    bitsum.domain == add.domain /\ mul.domain == add.domain /\
                    F.numeral (App zero []) == Some (p, 0) /\
                    F.numeral (App coeff []) == Some (p, (-3) % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (R.mk_eq_expr (App add [x; App bitsum [y; x]]) (App zero []))
                                   (R.mk_eq_expr y (App mul [App coeff []; x])))) =
  let s = F.ff_sort p in
  let z = App zero [] in
  let k = App coeff [] in
  let bs = App bitsum [y; x] in
  let sum = App add [x; bs] in
  let prod = App mul [k; x] in
  let lhs = R.mk_eq_expr sum z in
  let rhs = R.mk_eq_expr y prod in
  V.lemma_sort_eq add.range s;
  V.lemma_sort_eq bitsum.range s;
  V.lemma_sort_eq mul.range s;
  assert (add.range == s /\ bitsum.range == s /\ mul.range == s);
  assert (zero.domain == [] /\ zero.range == s);
  assert (coeff.domain == [] /\ coeff.range == s);
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort y) s;
  V.lemma_sort_eq (get_sort k) s;
  V.lemma_sort_eq (get_sort bs) s;
  assert (D.scoped scope z /\ D.scoped scope k);
  assert (D.scoped scope bs);
  assert (D.scoped scope sum /\ D.scoped scope prod);
  F.lemma_evaluate_numeral_at schema p m scope rho zero 0;
  F.lemma_evaluate_numeral_at schema p m scope rho coeff ((-3) % p);
  lemma_binary_projection schema p m scope rho bitsum F.op_ff_bitsum y x;
  lemma_binary_projection schema p m scope rho add F.op_ff_add x bs;
  lemma_binary_projection schema p m scope rho mul F.op_ff_mul k x;
  let vx = F.evaluate_at schema p m scope rho x in
  let vy = F.evaluate_at schema p m scope rho y in
  let u = m.project vx in
  let v = m.project vy in
  m.project_range vx;
  m.project_range vy;
  lemma_calculate_sides p u v;
  lemma_solve_zero p (3 * u) v;
  lemma_field_equation schema p m scope rho sum z;
  lemma_field_equation schema p m scope rho y prod;
  SS.lemma_boolean_iff (F.truth_at schema p m scope rho lhs) (F.truth_at schema p m scope rho rhs);
  SS.lemma_boolean_equality_at schema m.booleans m.scalar_model (F.override schema p m) scope rho lhs rhs
