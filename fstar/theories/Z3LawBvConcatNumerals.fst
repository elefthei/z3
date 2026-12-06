module Z3LawBvConcatNumerals

module BV = Z3BvTheory
module M = FStar.Math.Lemmas

let lemma_bv_concat_numerals (m n:pos)
    (a:int{0 <= a /\ a < pow2 m}) (b:int{0 <= b /\ b < pow2 n})
  : Lemma (BV.bv_concat #m #n (BV.bv_of_int #m a) (BV.bv_of_int #n b) ==
           BV.bv_of_int #(m + n) (a * pow2 n + b)) =
  let hi = BV.bv_of_int #m a in
  let lo = BV.bv_of_int #n b in
  M.small_mod a (pow2 m);
  M.small_mod b (pow2 n);
  assert (hi == a /\ lo == b);
  let combined : BV.bv (m + n) = BV.bv_concat #m #n hi lo in
  assert ((combined <: int) == a * pow2 n + b);
  M.small_mod combined (pow2 (m + n))
