module Z3LawBvExtractHighOperandOfConcat

module BV = Z3BvTheory
module S = Z3SortedBv
module M = FStar.Math.Lemmas

let lemma_bv_extract_high_operand_of_concat (m n:pos) (h:BV.bv m) (l:BV.bv n)
  : Lemma (BV.bv_extract #(m + n) (m + n - 1) n (BV.bv_concat #m #n h l) == h) =
  let z = BV.bv_concat #m #n h l in
  assert (z == h * pow2 n + l);
  S.lemma_split_numeral h l z (pow2 n);
  assert (z / pow2 n == h);
  M.small_mod h (pow2 m)
