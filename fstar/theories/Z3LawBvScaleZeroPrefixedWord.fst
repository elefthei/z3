module Z3LawBvScaleZeroPrefixedWord

module BV = Z3BvTheory
module M = FStar.Math.Lemmas

let lemma_bv_scale_zero_prefixed_word (w k:pos) (x:BV.bv w)
    (c:int{0 <= c /\ c < pow2 (k + w)})
  : Lemma (BV.bvmul #(k + w) (BV.bv_of_int #(k + w) c)
             (BV.bv_concat #k #w (BV.bv_of_int #k 0) x) ==
           BV.bv_of_int #(k + w) ((c * x) % pow2 (k + w))) =
  let width = k + w in
  let p = pow2 width in
  let extended = BV.bv_concat #k #w (BV.bv_of_int #k 0) x in
  M.small_mod 0 (pow2 k);
  assert (BV.bv_of_int #k 0 == 0);
  assert ((extended <: int) == x);
  M.small_mod c p;
  assert (BV.bv_of_int #width c == c);
  assert (BV.bvmul #width (BV.bv_of_int #width c) extended == (c * x) % p);
  M.lemma_mod_twice (c * x) p
