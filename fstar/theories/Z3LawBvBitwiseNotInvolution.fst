module Z3LawBvBitwiseNotInvolution

module BV = Z3BvTheory
module S = Z3SortedBv

let lemma_bv_bitwise_not_involution (w:pos) (x:BV.bv w)
  : Lemma (BV.bvnot #w (BV.bvnot #w x) == x) =
  S.lemma_not_number w x;
  S.lemma_not_number w (BV.bvnot #w x)
