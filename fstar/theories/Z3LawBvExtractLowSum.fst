module Z3LawBvExtractLowSum

module BV = Z3BvTheory
module M = FStar.Math.Lemmas

private let lemma_low_residue (w:pos) (k:pos{k <= w}) (v:BV.bv w)
  : Lemma (BV.bv_extract #w (k - 1) 0 v == v % pow2 k) =
  assert_norm (pow2 0 == 1);
  assert (v / 1 == v)

let lemma_bv_extract_low_sum (w:pos) (k:pos{k <= w}) (x y:BV.bv w)
  : Lemma (BV.bv_extract #w (k - 1) 0 (BV.bvadd #w x y) ==
           BV.bvadd #k (BV.bv_extract #w (k - 1) 0 x)
                       (BV.bv_extract #w (k - 1) 0 y)) =
  let p = pow2 k in
  let z = BV.bvadd #w x y in
  assert (z == (x + y) % pow2 w);
  lemma_low_residue w k z;
  M.pow2_modulo_modulo_lemma_1 (x + y) k w;
  assert (BV.bv_extract #w (k - 1) 0 z == (x + y) % p);
  lemma_low_residue w k x;
  lemma_low_residue w k y;
  M.lemma_mod_plus_distr_l x y p;
  M.lemma_mod_plus_distr_r (x % p) y p
