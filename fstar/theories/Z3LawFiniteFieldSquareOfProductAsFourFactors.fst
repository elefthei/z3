module Z3LawFiniteFieldSquareOfProductAsFourFactors

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_binary_product (p:pos{2 <= p}) (u v:int)
  : Lemma (F.product_mod p [u; v] == (u * v) % p) =
  M.small_mod 1 p;
  assert (F.product_mod p [v] == v % p);
  M.lemma_mod_mul_distr_r u v p

private let lemma_square_residues (p:pos{2 <= p}) (u v:int)
  : Lemma (let t = F.calculate p F.op_ff_mul [u; v] in
           F.calculate p F.op_ff_mul [t; t] == F.calculate p F.op_ff_mul [u; u; v; v]) =
  let z = u * v in
  let t = F.calculate p F.op_ff_mul [u; v] in
  lemma_binary_product p u v;
  lemma_binary_product p t t;
  M.lemma_mod_mul_distr_l z z p;
  M.lemma_mod_mul_distr_r (z % p) z p;
  assert (F.calculate p F.op_ff_mul [t; t] == (z * z) % p);
  lemma_binary_product p v v;
  M.lemma_mod_mul_distr_r u (v * v) p;
  assert (F.product_mod p [u; v; v] == (u * (v * v)) % p);
  M.lemma_mod_mul_distr_r u (u * (v * v)) p;
  assert (F.calculate p F.op_ff_mul [u; u; v; v] == (u * (u * (v * v))) % p);
  F.lemma_mul4 u v u v;
  M.paren_mul_right u u (v * v)

let lemma_ff_square_of_product_as_four_factors
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (a:expr{D.scoped scope a /\ get_sort a == F.ff_sort p})
    (b:expr{D.scoped scope b /\ get_sort b == F.ff_sort p})
    (mul2 mul4:func_decl)
  : Lemma (requires F.operation_of mul2 == Some (p, F.op_ff_mul) /\
                    F.operation_of mul4 == Some (p, F.op_ff_mul) /\
                    mul2.domain == [F.ff_sort p; F.ff_sort p] /\
                    mul4.domain == [F.ff_sort p; F.ff_sort p; F.ff_sort p; F.ff_sort p])
          (ensures (let ab = App mul2 [a; b] in
                    F.truth_at schema p m scope rho
                      (R.mk_eq_expr (App mul2 [ab; ab]) (App mul4 [a; a; b; b])))) =
  let s = F.ff_sort p in
  let ab = App mul2 [a; b] in
  let lhs = App mul2 [ab; ab] in
  let rhs = App mul4 [a; a; b; b] in
  V.lemma_sort_eq mul2.range s;
  assert (mul2.range == s);
  V.lemma_sort_eq mul4.range s;
  assert (mul4.range == s);
  V.lemma_sort_eq (get_sort a) s;
  V.lemma_sort_eq (get_sort b) s;
  V.lemma_sort_eq (get_sort ab) s;
  assert (D.scoped scope ab);
  assert (D.scoped_args scope [b; b] /\ sorts_match [b; b] [s; s]);
  assert (D.scoped_args scope [a; b; b] /\ sorts_match [a; b; b] [s; s; s]);
  assert (D.scoped scope lhs /\ D.scoped scope rhs);
  let va = F.evaluate_at schema p m scope rho a in
  let vb = F.evaluate_at schema p m scope rho b in
  let vab = F.evaluate_at schema p m scope rho ab in
  let sigma = S.signature schema in
  let i = F.interpretation schema p m in
  assert (V.evaluate_args sigma i scope rho [a; b] mul2.domain == [va; vb]);
  assert (V.evaluate_args sigma i scope rho [ab; ab] mul2.domain == [vab; vab]);
  assert (V.evaluate_args sigma i scope rho [a; b; b] [s; s; s] == [va; vb; vb]);
  assert (V.evaluate_args sigma i scope rho [a; a; b; b] mul4.domain == [va; va; vb; vb]);
  let u = m.project va in
  let v = m.project vb in
  let t = m.project vab in
  assert (F.projections m.project [va; vb] == [u; v]);
  assert (F.projections m.project [vab; vab] == [t; t]);
  assert (F.projections m.project [va; vb; vb] == [u; v; v]);
  assert (F.projections m.project [va; va; vb; vb] == [u; u; v; v]);
  F.lemma_evaluate_operation_at schema p m scope rho mul2 [a; b] F.op_ff_mul;
  assert (t == F.calculate p F.op_ff_mul [u; v]);
  F.lemma_evaluate_operation_at schema p m scope rho mul2 [ab; ab] F.op_ff_mul;
  F.lemma_evaluate_operation_at schema p m scope rho mul4 [a; a; b; b] F.op_ff_mul;
  lemma_square_residues p u v;
  let vl = F.evaluate_at schema p m scope rho lhs in
  let vr = F.evaluate_at schema p m scope rho rhs in
  assert (m.project vl == m.project vr);
  m.project_reflection vl vr;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs rhs
