module Z3LawFiniteFieldBinaryBitsumExpansion

#set-options "--fuel 4 --ifuel 2 --z3rlimit 120"

open Z3AstTheory
module F = Z3SortedFiniteField
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module V = Z3DatatypeValue
module SS = Z3SortedSemantics
module M = FStar.Math.Lemmas

private let lemma_calculate_bitsum (p:pos{2 <= p}) (u:int) (v:int{0 <= v /\ v < p})
  : Lemma (F.calculate p F.op_ff_bitsum [u; v] ==
           F.calculate p F.op_ff_add [u; F.calculate p F.op_ff_mul [2 % p; v]]) =
  let weighted = (2 * v) % p in
  M.small_mod 1 p;
  M.small_mod v p;
  assert (F.product_mod p [v] == v);
  M.lemma_mod_mul_distr_l 2 v p;
  assert (F.calculate p F.op_ff_mul [2 % p; v] == weighted);
  assert (F.bitsum_mod p 2 [v] == weighted);
  M.lemma_mod_twice (2 * v) p;
  assert (F.sum_mod p [weighted] == weighted)

private let lemma_binary_projection
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos) (m:F.model base schema p)
    (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (f:func_decl) (op:decl_kind) (x:expr{D.scoped scope x}) (y:expr{D.scoped scope y})
  : Lemma (requires F.operation_of f == Some (p, op) /\
                    f.domain == [F.ff_sort p; F.ff_sort p] /\ D.scoped scope (App f [x; y]))
          (ensures m.project (F.evaluate_at schema p m scope rho (App f [x; y])) ==
                   F.calculate p op [m.project (F.evaluate_at schema p m scope rho x);
                                     m.project (F.evaluate_at schema p m scope rho y)]) =
  let vx = F.evaluate_at schema p m scope rho x in
  let vy = F.evaluate_at schema p m scope rho y in
  assert (V.evaluate_args (S.signature schema) (F.interpretation schema p m)
            scope rho [x; y] f.domain == [vx; vy]);
  assert (F.projections m.project [vx; vy] == [m.project vx; m.project vy]);
  F.lemma_evaluate_operation_at schema p m scope rho f [x; y] op

let lemma_ff_binary_bitsum_expansion
    (#base:sort -> Type0) (schema:S.checked_schema) (p:pos{2 <= p})
    (m:F.model base schema p) (scope:list sort) (rho:V.environment base (S.signature schema) scope)
    (a:expr{D.scoped scope a /\ get_sort a == F.ff_sort p})
    (b:expr{D.scoped scope b /\ get_sort b == F.ff_sort p})
    (bitsum add mul coeff:func_decl)
  : Lemma (requires F.operation_of bitsum == Some (p, F.op_ff_bitsum) /\
                    F.operation_of add == Some (p, F.op_ff_add) /\
                    F.operation_of mul == Some (p, F.op_ff_mul) /\
                    bitsum.domain == [F.ff_sort p; F.ff_sort p] /\
                    add.domain == bitsum.domain /\ mul.domain == bitsum.domain /\
                    F.numeral (App coeff []) == Some (p, 2 % p))
          (ensures F.truth_at schema p m scope rho
                     (R.mk_eq_expr (App bitsum [a; b])
                                   (App add [a; App mul [App coeff []; b]]))) =
  let s = F.ff_sort p in
  let c = App coeff [] in
  let scaled = App mul [c; b] in
  let lhs = App bitsum [a; b] in
  let rhs = App add [a; scaled] in
  V.lemma_sort_eq bitsum.range s;
  V.lemma_sort_eq add.range s;
  V.lemma_sort_eq mul.range s;
  assert (bitsum.range == s /\ add.range == s /\ mul.range == s);
  assert (coeff.range == s /\ coeff.domain == []);
  V.lemma_sort_eq (get_sort a) s;
  V.lemma_sort_eq (get_sort b) s;
  V.lemma_sort_eq (get_sort c) s;
  V.lemma_sort_eq (get_sort scaled) s;
  assert (D.scoped scope c);
  assert (D.scoped scope scaled);
  assert (D.scoped scope lhs /\ D.scoped scope rhs);
  F.lemma_evaluate_numeral_at schema p m scope rho coeff (2 % p);
  lemma_binary_projection schema p m scope rho bitsum F.op_ff_bitsum a b;
  lemma_binary_projection schema p m scope rho mul F.op_ff_mul c b;
  lemma_binary_projection schema p m scope rho add F.op_ff_add a scaled;
  let va = F.evaluate_at schema p m scope rho a in
  let vb = F.evaluate_at schema p m scope rho b in
  m.project_range vb;
  lemma_calculate_bitsum p (m.project va) (m.project vb);
  let vl = F.evaluate_at schema p m scope rho lhs in
  let vr = F.evaluate_at schema p m scope rho rhs in
  assert (m.project vl == m.project vr);
  m.project_reflection vl vr;
  SS.lemma_equality_at schema m.booleans m.scalar_model (F.override schema p m)
    scope rho lhs rhs
