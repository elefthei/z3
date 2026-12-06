module Z3LawBvAndAsNotOrOfNots

module BV = Z3BvTheory
module U = FStar.UInt

let lemma_bv_and_as_not_or_of_nots (w:pos) (x y:BV.bv w)
  : Lemma (BV.bvand #w x y ==
           BV.bvnot #w (BV.bvor #w (BV.bvnot #w x) (BV.bvnot #w y))) =
  let nx = BV.bvnot #w x in
  let ny = BV.bvnot #w y in
  let joined = BV.bvor #w nx ny in
  let lhs = BV.bvand #w x y in
  let rhs = BV.bvnot #w joined in
  let same_bit (i:nat{i < w}) : Lemma (U.nth #w lhs i == U.nth #w rhs i) =
    U.logand_definition #w x y i;
    U.lognot_definition #w x i;
    U.lognot_definition #w y i;
    U.logor_definition #w nx ny i;
    U.lognot_definition #w joined i in
  let lv = U.to_vec #w lhs in
  let rv = U.to_vec #w rhs in
  let same_index (i:nat{i < w})
    : Lemma (FStar.Seq.index lv i == FStar.Seq.index rv i) = same_bit i in
  FStar.Classical.forall_intro same_index;
  FStar.Seq.lemma_eq_intro lv rv;
  assert (U.from_vec lv == lhs);
  assert (U.from_vec rv == rhs)
