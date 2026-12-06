module Z3LawArrayReadAfterWriteDifferentIndex

#set-options "--fuel 4 --ifuel 2 --z3rlimit 100"

open Z3AstTheory
module A = Z3SortedArray
module B = Z3SortedBooleanRewrite
module D = Z3ExprScope
module R = Z3ClauseSyntax
module S = Z3DatatypeSignature
module T = Z3SortedSemantics
module V = Z3DatatypeValue

private let lemma_eq_shape (scope:list sort) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ get_sort a == get_sort b)
          (ensures D.scoped scope (R.mk_eq_expr a b) /\ get_sort (R.mk_eq_expr a b) == bool_sort) =
  V.lemma_sort_eq (get_sort a) (get_sort a);
  V.lemma_sort_eq (get_sort b) (get_sort a);
  assert (sorts_match [a; b] [get_sort a; get_sort a])

(* Clause form: either the indices have the same value in rho, or the
   read at j has the same value before and after the write at i. *)
let lemma_array_read_after_write_different_index
    (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (core:T.scalar_model base)
    (other:V.interpretation base (S.signature s)) (m:A.family base (S.signature s))
    (scope:list sort) (rho:V.environment base (S.signature s) scope)
    (index:sort) (element:sort{m.supports index element})
    (a:expr{D.scoped scope a /\ get_sort a == ArraySort [index] element})
    (i:expr{D.scoped scope i /\ get_sort i == index})
    (j:expr{D.scoped scope j /\ get_sort j == index})
    (v:expr{D.scoped scope v /\ get_sort v == element})
  : Lemma (requires A.model s bc core other m)
          (ensures (let stored = App (A.store_decl index element) [a; i; v] in
                    let sel = A.select_decl index element in
                    let args = [R.mk_eq_expr i j;
                                R.mk_eq_expr (App sel [a; j]) (App sel [stored; j])] in
                    T.truth_at s bc core other scope rho (App (R.or_decl args) args))) =
  let stored = App (A.store_decl index element) [a; i; v] in
  let sel = A.select_decl index element in
  let old_read = App sel [a; j] in
  let new_read = App sel [stored; j] in
  let keys_equal = R.mk_eq_expr i j in
  let reads_equal = R.mk_eq_expr old_read new_read in
  A.lemma_scope_store scope index element a i v;
  A.lemma_scope_select scope index element a j;
  A.lemma_scope_select scope index element stored j;
  lemma_eq_shape scope i j;
  lemma_eq_shape scope old_read new_read;
  B.lemma_or_at s bc core other scope rho keys_equal reads_equal;
  T.lemma_equality_at s bc core other scope rho i j;
  if T.truth_at s bc core other scope rho keys_equal then ()
  else (
    let vi = T.evaluate_at s bc core other scope rho i in
    let vj = T.evaluate_at s bc core other scope rho j in
    assert (~(vi == vj));
    A.lemma_store s bc core other m scope rho index element a i v;
    A.lemma_select s bc core other m scope rho index element a j;
    A.lemma_select s bc core other m scope rho index element stored j;
    A.lemma_read_other (m.arrays index element)
      (T.evaluate_at s bc core other scope rho a) vi vj
      (T.evaluate_at s bc core other scope rho v);
    T.lemma_equality_at s bc core other scope rho old_read new_read)
