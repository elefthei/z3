module Z3LawBvBitwiseNotNumeral

module BV = Z3BvTheory
module S = Z3SortedBv
module M = FStar.Math.Lemmas

let lemma_bv_bitwise_not_numeral (w:pos) (n:int{0 <= n /\ n < pow2 w})
  : Lemma (BV.bvnot #w (BV.bv_of_int #w n) ==
           BV.bv_of_int #w (pow2 w - 1 - n)) =
  let p = pow2 w in
  M.small_mod n p;
  assert (BV.bv_of_int #w n == n);
  S.lemma_not_number w (BV.bv_of_int #w n);
  M.small_mod (p - 1 - n) p
