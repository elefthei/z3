module Z3LawBvUnsignedLeSmallBound

module BV = Z3BvTheory
module S = Z3SortedBv
module M = FStar.Math.Lemmas

private let lemma_compare_remainder (p:pos) (x:nat) (c:nat{c < p})
  : Lemma ((x <= c) <==> (x / p == 0 /\ x % p <= c)) =
  if x <= c then (
    M.small_div x p;
    M.small_mod x p)
  else if x / p = 0 then (
    M.lemma_div_mod x p;
    assert (x % p == x))

let lemma_bv_unsigned_le_small_bound (w:pos) (k:pos{k < w}) (x:BV.bv w)
    (c:int{0 <= c /\ c < pow2 k})
  : Lemma (let b = BV.bv_of_int #w c in
           BV.bv_ule #w x b <==>
           (BV.bv_extract #w (w - 1) k x == BV.bv_of_int #(w - k) 0 /\
            BV.bv_ule #k (BV.bv_extract #w (k - 1) 0 x)
                         (BV.bv_extract #w (k - 1) 0 b))) =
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
  S.lemma_div_bound h k x;
  M.small_mod (x / p) (pow2 h);
  assert (BV.bv_extract #w (w - 1) k x == x / p);
  M.small_mod 0 (pow2 h);
  lemma_compare_remainder p x c
