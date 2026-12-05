module Z3LawBvUnsignedLtAsNotReverseLe

module BV = Z3BvTheory

let lemma_bv_unsigned_lt_as_not_reverse_le (w:pos) (x y:BV.bv w)
  : Lemma (BV.bv_ult #w x y == not (BV.bv_ule #w y x)) =
  assert ((x < y) == not (y <= x))
