module Z3LawBvNegateNumeral

module BV = Z3BvTheory
module M = FStar.Math.Lemmas

let lemma_bv_negate_numeral (w:pos) (n:int{0 <= n /\ n < pow2 w})
  : Lemma (BV.bvneg #w (BV.bv_of_int #w n) ==
           BV.bv_of_int #w ((-n) % pow2 w)) =
  let p = pow2 w in
  M.small_mod n p;
  assert (BV.bv_of_int #w n == n);
  M.lemma_mod_plus (-n) 1 p;
  assert (BV.bvneg #w (BV.bv_of_int #w n) == (-n) % p);
  M.lemma_mod_twice (-n) p
