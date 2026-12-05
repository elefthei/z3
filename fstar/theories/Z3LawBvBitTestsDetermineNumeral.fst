module Z3LawBvBitTestsDetermineNumeral

module BV = Z3BvTheory
module C = Z3LawBvConcatEqualsSlices
module M = FStar.Math.Lemmas

(* Test a single indexed slice; j = 0 tests the least significant bit. *)
let bit_test (w:pos) (x:BV.bv w) (j:nat{j < w}) : bool =
  (BV.bv_extract #w j j x <: int) = 1

(* Decide equality of the two digits before using any facts about words
   or indexed slices. A failed test for one leaves only zero. *)
private let lemma_same_digit (a b:int)
  : Lemma (requires (a % 2 = 1) == (b % 2 = 1))
          (ensures a % 2 == b % 2) =
  assert (0 <= a % 2 /\ a % 2 < 2);
  assert (0 <= b % 2 /\ b % 2 < 2);
  if a % 2 = 1 then assert (b % 2 == 1)
  else (
    assert (b % 2 <> 1);
    assert (a % 2 == 0 /\ b % 2 == 0))

let lemma_bv_bit_tests_determine_numeral (w:pos) (x:BV.bv w)
    (n:int{0 <= n /\ n < pow2 w})
  : Lemma (requires forall (j:nat{j < w}).
                      bit_test w x j == ((n / pow2 j) % 2 = 1))
          (ensures x == BV.bv_of_int #w n) =
  assert_norm (pow2 1 == 2);
  M.small_mod n (pow2 w);
  let v = BV.bv_of_int #w n in
  assert (v == n);
  assert (C.word_bits w 1 == w);
  let bits : C.words w 1 = fun j -> C.word_slice w 1 v j in
  let numeral_bits (j:nat{j < w}) : Lemma (bits j == C.word_slice w 1 v j) = () in
  FStar.Classical.forall_intro numeral_bits;
  C.lemma_bv_concat_equals_slices w 1 v bits;
  assert (v == C.concat_words w 1 bits);
  let operand_bits (j:nat{j < w}) : Lemma (bits j == C.word_slice w 1 x j) =
    let qx = x / pow2 j in
    let qn = n / pow2 j in
    assert (bit_test w x j == (qn % 2 = 1));
    assert (bit_test w x j == (qx % 2 = 1));
    lemma_same_digit qx qn;
    assert (C.word_bits j 1 == j);
    assert (bits j == qn % 2);
    assert (C.word_slice w 1 x j == qx % 2) in
  FStar.Classical.forall_intro operand_bits;
  C.lemma_bv_concat_equals_slices w 1 x bits
