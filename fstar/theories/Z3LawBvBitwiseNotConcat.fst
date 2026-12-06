module Z3LawBvBitwiseNotConcat

module BV = Z3BvTheory
module S = Z3SortedBv

let lemma_bv_bitwise_not_concat (m n:pos) (x:BV.bv m) (y:BV.bv n)
  : Lemma (BV.bvnot #(m + n) (BV.bv_concat #m #n x y) ==
           BV.bv_concat #m #n (BV.bvnot #m x) (BV.bvnot #n y)) =
  let z = BV.bv_concat #m #n x y in
  assert (z == x * pow2 n + y);
  S.lemma_not_concat_numbers m n x y z
