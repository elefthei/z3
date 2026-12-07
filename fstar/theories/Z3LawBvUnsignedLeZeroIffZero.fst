module Z3LawBvUnsignedLeZeroIffZero

module BV = Z3BvTheory

let lemma_bv_unsigned_le_zero_iff_zero (w:pos) (x:BV.bv w)
  : Lemma (BV.bv_ule #w x (BV.bv_of_int #w 0) <==> x == BV.bv_of_int #w 0) =
  FStar.Math.Lemmas.small_mod 0 (pow2 w);
  assert (BV.bv_of_int #w 0 == 0);
  assert (0 <= x)
