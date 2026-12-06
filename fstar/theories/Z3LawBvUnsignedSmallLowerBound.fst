module Z3LawBvUnsignedSmallLowerBound

module BV = Z3BvTheory
module S = Z3SortedBv
module M = FStar.Math.Lemmas

let lemma_bv_unsigned_small_lower_bound (w:pos) (k:pos{k < w}) (x:BV.bv w)
    (c:int{0 <= c /\ c < pow2 k})
  : Lemma (let b = BV.bv_of_int #w c in
           BV.bv_ule #w b x <==>
           (BV.bv_extract #w (w - 1) k x == BV.bv_of_int #(w - k) 0 ==>
            BV.bv_ule #k (BV.bv_extract #w (k - 1) 0 b)
                         (BV.bv_extract #w (k - 1) 0 x))) =
  let h = w - k in
  let p = pow2 k in
  let b = BV.bv_of_int #w c in
  M.pow2_plus h k;
  M.lemma_mult_le_right p 1 (pow2 h);
  assert (p <= pow2 w);
  M.small_mod c (pow2 w);
  assert (b == c);
  assert_norm (pow2 0 == 1);
  M.small_mod c p;
  assert (BV.bv_extract #w (k - 1) 0 b == c);
  assert (BV.bv_extract #w (k - 1) 0 x == x % p);
  assert (BV.bv_extract #w (w - 1) k x == (x / p) % pow2 h);
  M.small_mod 0 (pow2 h);
  assert (BV.bv_of_int #h 0 == 0);
  S.lemma_split_compare w k c x
