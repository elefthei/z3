module Z3LawBvUnsignedLeNumerals

module BV = Z3BvTheory
module M = FStar.Math.Lemmas

let lemma_bv_unsigned_le_numerals (w:pos)
    (a:int{0 <= a /\ a < pow2 w}) (b:int{0 <= b /\ b < pow2 w})
  : Lemma (BV.bv_ule #w (BV.bv_of_int #w a) (BV.bv_of_int #w b) == (a <= b)) =
  M.small_mod a (pow2 w);
  M.small_mod b (pow2 w);
  assert (BV.bv_of_int #w a == a /\ BV.bv_of_int #w b == b)
