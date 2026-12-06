module Z3LawBvExtractBitwiseNot

module BV = Z3BvTheory
module S = Z3SortedBv
module M = FStar.Math.Lemmas

(* If z = q * radix + r, subtracting z from blocks * radix - 1
   complements the quotient and the remainder without a borrow. *)
private let lemma_complement_parts (blocks radix:pos) (z:nat)
  : Lemma (let c = blocks * radix - 1 - z in
           c / radix == blocks - 1 - z / radix /\
           c % radix == radix - 1 - z % radix) =
  let q = z / radix in
  let r = z % radix in
  M.lemma_mod_lt z radix;
  S.lemma_split_numeral q r z radix;
  assert (q * radix + r == z);
  let qc = blocks - 1 - q in
  let rc = radix - 1 - r in
  M.distributivity_sub_left blocks 1 radix;
  M.distributivity_sub_left (blocks - 1) q radix;
  assert (qc * radix + rc == blocks * radix - 1 - z);
  S.lemma_split_numeral qc rc (blocks * radix - 1 - z) radix

let lemma_bv_extract_bitwise_not (w:pos) (x:BV.bv w)
    (hi:nat{hi < w}) (lo:nat{lo <= hi})
  : Lemma (BV.bv_extract #w hi lo (BV.bvnot #w x) ==
           BV.bvnot #(hi - lo + 1) (BV.bv_extract #w hi lo x)) =
  let d = hi - lo + 1 in
  let remaining = w - lo in
  let top = w - (hi + 1) in
  let b = pow2 lo in
  let s = pow2 d in
  let q = x / b in
  let slice = BV.bv_extract #w hi lo x in
  S.lemma_not_number w x;
  M.pow2_plus remaining lo;
  assert (pow2 w == pow2 remaining * b);
  lemma_complement_parts (pow2 remaining) b x;
  assert ((BV.bvnot #w x) / b == pow2 remaining - 1 - q);
  M.pow2_plus top d;
  assert (pow2 remaining == pow2 top * s);
  lemma_complement_parts (pow2 top) s q;
  assert (BV.bv_extract #w hi lo (BV.bvnot #w x) == s - 1 - (q % s));
  assert (slice == q % s);
  S.lemma_not_number d slice
