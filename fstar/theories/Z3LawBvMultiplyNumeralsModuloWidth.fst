module Z3LawBvMultiplyNumeralsModuloWidth

module BV = Z3BvTheory
module M = FStar.Math.Lemmas

let lemma_bv_multiply_numerals_modulo_width (w:pos)
    (a:int{0 <= a /\ a < pow2 w}) (b:int{0 <= b /\ b < pow2 w})
  : Lemma (BV.bvmul #w (BV.bv_of_int #w a) (BV.bv_of_int #w b) ==
           BV.bv_of_int #w ((a * b) % pow2 w)) =
  let p = pow2 w in
  M.small_mod a p;
  M.small_mod b p;
  assert (BV.bvmul #w (BV.bv_of_int #w a) (BV.bv_of_int #w b) == (a * b) % p);
  M.lemma_mod_twice (a * b) p
