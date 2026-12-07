module Z3LawBvExtractHighAcrossConcat

module BV = Z3BvTheory
module S = Z3SortedBv
module M = FStar.Math.Lemmas

let lemma_bv_extract_high_across_concat (m n:pos) (k:pos{k < n})
                                        (x:BV.bv m) (y:BV.bv n)
  : Lemma (BV.bv_extract #(m + n) (m + n - 1) k (BV.bv_concat #m #n x y) ==
           BV.bv_concat #m #(n - k) x (BV.bv_extract #n (n - 1) k y)) =
  let kept = n - k in
  let z = BV.bv_concat #m #n x y in
  let upper_y = BV.bv_extract #n (n - 1) k y in
  assert (z == x * pow2 n + y);
  assert (BV.bv_extract #(m + n) (m + n - 1) k z == (z / pow2 k) % pow2 (m + kept));
  assert (upper_y == (y / pow2 k) % pow2 kept);
  assert (BV.bv_concat #m #kept x upper_y == x * pow2 kept + upper_y);
  (* The slice takes the entire m-bit high operand. *)
  assert_norm (pow2 0 == 1);
  S.lemma_div_one x;
  M.small_mod x (pow2 m);
  S.lemma_extract_concat_across n m kept x y (m + n - 1) k
