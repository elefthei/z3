module Z3LawBvShiftLeftAsConcatZero

module BV = Z3BvTheory
module U = FStar.UInt
module M = FStar.Math.Lemmas

private let rec lemma_width_fits (w:nat)
  : Lemma (ensures w < pow2 w) (decreases w) =
  if w = 0 then assert_norm (pow2 0 == 1)
  else (
    lemma_width_fits (w - 1);
    M.pow2_plus 1 (w - 1);
    assert_norm (pow2 1 == 2);
    assert (pow2 w == 2 * pow2 (w - 1)))

let lemma_bv_shift_left_as_concat_zero (w:pos) (k:pos{k < w}) (x:BV.bv w)
  : Lemma (BV.bvshl #w x (BV.bv_of_int #w k) ==
           BV.bv_concat #(w - k) #k (BV.bv_extract #w (w - k - 1) 0 x)
                                    (BV.bv_of_int #k 0)) =
  let h = w - k in
  let kept = BV.bv_extract #w (h - 1) 0 x in
  lemma_width_fits w;
  M.small_mod k (pow2 w);
  assert (BV.bv_of_int #w k == k);
  assert_norm (pow2 0 == 1);
  assert (kept == x % pow2 h);
  M.small_mod 0 (pow2 k);
  assert (BV.bv_concat #h #k kept (BV.bv_of_int #k 0) == kept * pow2 k);
  M.pow2_multiplication_modulo_lemma_2 x w k;
  M.swap_mul x (pow2 k);
  M.swap_mul (x % pow2 h) (pow2 k);
  U.shift_left_value_lemma #w x k
