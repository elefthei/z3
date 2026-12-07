module Z3LawBvOffsetConcatEqualsSlices

module BV = Z3BvTheory
module S = Z3SortedBv
module M = FStar.Math.Lemmas

private let lemma_move_offset (w:pos) (c z d:BV.bv w)
  : Lemma ((BV.bvadd #w c z == d) <==> (z == BV.bvsub #w d c)) =
  let p = pow2 w in
  M.lemma_mod_plus (d - c) 1 p;
  assert (BV.bvsub #w d c == (d - c) % p);
  M.small_mod z p;
  M.lemma_mod_plus_distr_l (c + z) (-c) p;
  assert ((((c + z) % p) - c) % p == z);
  M.small_mod d p;
  M.lemma_mod_plus_distr_r c (d - c) p;
  assert ((c + ((d - c) % p)) % p == d)

let lemma_bv_offset_concat_equals_slices (m n:pos) (h:BV.bv m) (l:BV.bv n)
                                        (c d:BV.bv (m + n))
  : Lemma (let w = m + n in
           let r = BV.bvsub #w d c in
           (BV.bvadd #w c (BV.bv_concat #m #n h l) == d) <==>
           (l == BV.bv_extract #w (n - 1) 0 r /\ h == BV.bv_extract #w (w - 1) n r)) =
  let w = m + n in
  let base = pow2 n in
  let z = BV.bv_concat #m #n h l in
  let r = BV.bvsub #w d c in
  lemma_move_offset w c z d;
  assert (z == h * base + l);
  S.lemma_split_numeral h l r base;
  assert_norm (pow2 0 == 1);
  S.lemma_div_one r;
  assert (BV.bv_extract #w (n - 1) 0 r == r % base);
  S.lemma_div_bound m n r;
  M.small_mod (r / base) (pow2 m);
  assert (BV.bv_extract #w (w - 1) n r == r / base)
