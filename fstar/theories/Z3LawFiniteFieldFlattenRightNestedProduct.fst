module Z3LawFiniteFieldFlattenRightNestedProduct

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

(* The tail of the ternary product is the binary product of b and c.
   Feeding that tail back as a single operand only reduces it again. *)
private let lemma_flatten_residues (p:pos{2 <= p}) (a b c:int)
  : Lemma (F.calculate p F.op_ff_mul [a; F.calculate p F.op_ff_mul [b; c]] ==
           F.calculate p F.op_ff_mul [a; b; c]) =
  let tail = F.product_mod p [b; c] in
  assert (tail == (b * F.product_mod p [c]) % p);
  M.lemma_mod_twice (b * F.product_mod p [c]) p;
  M.small_mod 1 p;
  assert (F.product_mod p [tail] == tail);
  assert (F.product_mod p [a; b; c] == (a * tail) % p)

let lemma_ff_flatten_right_nested_product
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (a:expr{D.scoped scope a /\ get_sort a == F.ff_sort p})
    (b:expr{D.scoped scope b /\ get_sort b == F.ff_sort p})
    (c:expr{D.scoped scope c /\ get_sort c == F.ff_sort p})
    (mul2 mul3:func_decl)
  : Lemma (requires F.operation_of mul2 == Some (p, F.op_ff_mul) /\
                    F.operation_of mul3 == Some (p, F.op_ff_mul) /\
                    mul2.domain == [F.ff_sort p; F.ff_sort p] /\
                    mul3.domain == [F.ff_sort p; F.ff_sort p; F.ff_sort p])
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App mul2 [a; App mul2 [b; c]]) (App mul3 [a; b; c]))) =
  let s = F.ff_sort p in
  let inner = App mul2 [b; c] in
  let lhs = App mul2 [a; inner] in
  let rhs = App mul3 [a; b; c] in
  V.lemma_sort_eq mul2.range s;
  assert (mul2.range == s);
  V.lemma_sort_eq mul3.range s;
  assert (mul3.range == s);
  V.lemma_sort_eq (get_sort a) s;
  V.lemma_sort_eq (get_sort b) s;
  V.lemma_sort_eq (get_sort c) s;
  V.lemma_sort_eq (get_sort inner) s;
  assert (D.scoped_args scope [b; c] /\ sorts_match [b; c] mul2.domain);
  assert (D.scoped scope inner);
  assert (D.scoped scope lhs /\ D.scoped scope rhs);
  let va = F.evaluate_at schema p m scope rho a in
  let vb = F.evaluate_at schema p m scope rho b in
  let vc = F.evaluate_at schema p m scope rho c in
  let vi = F.evaluate_at schema p m scope rho inner in
  let sigma = S.signature schema in
  let i = F.interpretation schema p m in
  assert (V.evaluate_args sigma i scope rho [b; c] mul2.domain == [vb; vc]);
  assert (V.evaluate_args sigma i scope rho [a; inner] mul2.domain == [va; vi]);
  assert (V.evaluate_args sigma i scope rho [a; b; c] mul3.domain == [va; vb; vc]);
  let x = m.project va in
  let y = m.project vb in
  let z = m.project vc in
  assert (F.projections m.project [vb; vc] == [y; z]);
  assert (F.projections m.project [va; vi] == [x; m.project vi]);
  assert (F.projections m.project [va; vb; vc] == [x; y; z]);
  F.lemma_evaluate_operation_at schema p m scope rho mul2 [b; c] F.op_ff_mul;
  assert (m.project vi == F.calculate p F.op_ff_mul [y; z]);
  F.lemma_evaluate_operation_at schema p m scope rho mul2 [a; inner] F.op_ff_mul;
  F.lemma_evaluate_operation_at schema p m scope rho mul3 [a; b; c] F.op_ff_mul;
  lemma_flatten_residues p x y z;
  let vl = F.evaluate_at schema p m scope rho lhs in
  let vr = F.evaluate_at schema p m scope rho rhs in
  assert (m.project vl == m.project vr);
  m.project_reflection vl vr;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs rhs
