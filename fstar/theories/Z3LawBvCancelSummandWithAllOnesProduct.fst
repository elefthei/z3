module Z3LawBvCancelSummandWithAllOnesProduct

module BV = Z3BvTheory
module Sub = Z3LawBvSubAsAddMinusOneMul
module M = FStar.Math.Lemmas

let lemma_bv_cancel_summand_with_all_ones_product (w:pos) (x a:BV.bv w)
  : Lemma (BV.bvadd #w x (BV.bvadd #w a (BV.bvmul #w (BV.bv_of_int #w (pow2 w - 1)) x)) == a) =
  let p = pow2 w in
  Sub.lemma_bv_sub_as_add_minus_one_mul w a x;
  M.lemma_mod_plus (a - x) 1 p;
  assert (BV.bvsub #w a x == (a - x) % p);
  M.lemma_mod_plus_distr_r x (a - x) p;
  assert (x + (a - x) == a);
  M.small_mod a p
