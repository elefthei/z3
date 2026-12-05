module Z3LawBvCombineAdditiveConstants

module BV = Z3BvTheory
module M = FStar.Math.Lemmas

let lemma_bv_combine_additive_constants (w:pos) (x:BV.bv w)
    (a:int{0 <= a /\ a < pow2 w}) (b:int{0 <= b /\ b < pow2 w})
  : Lemma (BV.bvadd #w (BV.bvadd #w (BV.bv_of_int #w a) x) (BV.bv_of_int #w b) ==
           BV.bvadd #w (BV.bv_of_int #w ((a + b) % pow2 w)) x) =
  let p = pow2 w in
  let inner = BV.bvadd #w (BV.bv_of_int #w a) x in
  M.small_mod a p;
  M.small_mod b p;
  M.lemma_mod_plus_distr_l (a + x) b p;
  assert (BV.bvadd #w inner (BV.bv_of_int #w b) == ((a + x) + b) % p);
  assert ((a + x) + b == (a + b) + x);
  M.lemma_mod_twice (a + b) p;
  M.lemma_mod_plus_distr_l (a + b) x p
