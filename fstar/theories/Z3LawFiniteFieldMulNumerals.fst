module Z3LawFiniteFieldMulNumerals

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_numeral_shape (scope:list sort) (p:pos) (f:func_decl) (n:int)
  : Lemma (requires F.numeral (App f []) == Some (p, n))
          (ensures D.scoped scope (App f []) /\ get_sort (App f []) == F.ff_sort p) =
  assert (f.domain == [] /\ f.range == F.ff_sort p)

private let lemma_calculate_mul_numerals (p:pos{2 <= p}) (a:int) (b:int{0 <= b /\ b < p})
  : Lemma (F.calculate p F.op_ff_mul [a; b] == (a * b) % p) =
  M.small_mod 1 p;
  M.small_mod b p;
  assert (F.product_mod p [b] == b)

let lemma_ff_mul_numerals
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort)
    (rho:V.environment base (S.signature schema) scope)
    (a:int{0 <= a /\ a < p}) (b:int{0 <= b /\ b < p})
    (mul na nb nr:func_decl)
  : Lemma (requires F.operation_of mul == Some (p, F.op_ff_mul) /\
                    mul.domain == [F.ff_sort p; F.ff_sort p] /\
                    F.numeral (App na []) == Some (p, a) /\
                    F.numeral (App nb []) == Some (p, b) /\
                    F.numeral (App nr []) == Some (p, (a * b) % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App mul [App na []; App nb []]) (App nr []))) =
  let s = F.ff_sort p in
  let x = App na [] in
  let y = App nb [] in
  let lhs = App mul [x; y] in
  let rhs = App nr [] in
  let r = (a * b) % p in
  lemma_numeral_shape scope p na a;
  lemma_numeral_shape scope p nb b;
  lemma_numeral_shape scope p nr r;
  V.lemma_sort_eq mul.range s;
  assert (mul.range == s);
  V.lemma_sort_eq (get_sort x) s;
  V.lemma_sort_eq (get_sort y) s;
  assert (D.scoped scope lhs);
  F.lemma_evaluate_numeral_at schema p m scope rho na a;
  F.lemma_evaluate_numeral_at schema p m scope rho nb b;
  F.lemma_evaluate_numeral_at schema p m scope rho nr r;
  let vx = F.evaluate_at schema p m scope rho x in
  let vy = F.evaluate_at schema p m scope rho y in
  assert (V.evaluate_args (S.signature schema) (F.interpretation schema p m)
            scope rho [x; y] mul.domain == [vx; vy]);
  assert (F.projections m.project [vx; vy] == [a; b]);
  F.lemma_evaluate_operation_at schema p m scope rho mul [x; y] F.op_ff_mul;
  lemma_calculate_mul_numerals p a b;
  let vl = F.evaluate_at schema p m scope rho lhs in
  let vr = F.evaluate_at schema p m scope rho rhs in
  assert (m.project vl == r /\ m.project vr == r);
  m.project_reflection vl vr;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs rhs
