module Z3LawBvCancelInverseMultipliers

module BV = Z3BvTheory
module M = FStar.Math.Lemmas

let lemma_bv_cancel_inverse_multipliers (w:pos)
    (a:int{0 <= a /\ a < pow2 w}) (b:int{0 <= b /\ b < pow2 w}) (x:BV.bv w)
  : Lemma (requires (a * b) % pow2 w == 1)
          (ensures BV.bvmul #w (BV.bv_of_int #w a) (BV.bvmul #w (BV.bv_of_int #w b) x) == x) =
  let p = pow2 w in
  M.small_mod a p;
  M.small_mod b p;
  let inner = BV.bvmul #w (BV.bv_of_int #w b) x in
  assert (inner == (b * x) % p);
  assert (BV.bvmul #w (BV.bv_of_int #w a) inner == (a * inner) % p);
  M.lemma_mod_mul_distr_r a (b * x) p;
  M.paren_mul_right a b x;
  M.lemma_mod_mul_distr_l (a * b) x p;
  M.small_mod x p
