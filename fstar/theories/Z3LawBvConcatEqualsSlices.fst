module Z3LawBvConcatEqualsSlices

#set-options "--fuel 2 --ifuel 2 --z3rlimit 120"

module BV = Z3BvTheory
module S = Z3SortedBv
module M = FStar.Math.Lemmas

(* Index zero denotes the least significant word. *)
type words (n w:pos) = j:nat{j < n} -> BV.bv w

let word_bits (n:nat) (w:pos) : b:nat{b == n * w /\ (n > 0 ==> b > 0)} =
  M.lemma_mult_le_right w 0 n;
  (if n > 0 then M.lemma_mult_le_right w 1 n);
  n * w

private let lemma_succ_bits (j:nat) (w:pos)
  : Lemma (word_bits (j + 1) w == word_bits j w + w) =
  M.distributivity_add_left j 1 w

let higher_words (m w:pos) (x:words (m + 1) w) (j:nat{j < m}) : BV.bv w =
  x (j + 1)

let rec concat_words (n w:pos) (x:words n w)
  : Tot (BV.bv (word_bits n w)) (decreases n) =
  if n = 1 then x 0
  else (
    let m : pos = n - 1 in
    lemma_succ_bits m w;
    BV.bv_concat #(word_bits m w) #w (concat_words m w (higher_words m w x)) (x 0))

let word_slice (n w:pos) (t:BV.bv (word_bits n w)) (j:nat{j < n})
  : r:BV.bv w{r == (t / pow2 (word_bits j w)) % pow2 w} =
  let lo = word_bits j w in
  let stop = word_bits (j + 1) w in
  lemma_succ_bits j w;
  M.lemma_mult_le_right w (j + 1) n;
  assert (lo <= stop - 1 /\ stop - 1 < word_bits n w /\ stop - lo == w);
  BV.bv_extract #(word_bits n w) (stop - 1) lo t

let slices_match (n w:pos) (t:BV.bv (word_bits n w)) (x:words n w) : prop =
  forall (j:nat{j < n}). x j == word_slice n w t j

private let lemma_low_slice (n w:pos) (t:BV.bv (word_bits n w))
  : Lemma (word_slice n w t 0 == t % pow2 w) =
  assert (word_bits 0 w == 0);
  assert_norm (pow2 0 == 1);
  S.lemma_div_one t

(* Removing the low word leaves exactly the tests at indices 1 through m,
   now numbered 0 through m-1 in the quotient. *)
private let lemma_match_step (m w:pos) (t:BV.bv (word_bits (m + 1) w))
    (q:BV.bv (word_bits m w){q == t / pow2 w}) (x:words (m + 1) w)
  : Lemma (slices_match (m + 1) w t x <==>
           (x 0 == t % pow2 w /\ slices_match m w q (higher_words m w x))) =
  let xs = higher_words m w x in
  lemma_low_slice (m + 1) w t;
  let shifted (j:nat{j < m})
    : Lemma (word_slice m w q j == word_slice (m + 1) w t (j + 1)) =
    let lo = word_bits j w in
    lemma_succ_bits j w;
    M.pow2_plus w lo;
    M.division_multiplication_lemma t (pow2 w) (pow2 lo);
    assert (q / pow2 lo == t / pow2 (word_bits (j + 1) w)) in
  let forward (_:squash (slices_match (m + 1) w t x))
    : Lemma (x 0 == t % pow2 w /\ slices_match m w q xs) =
    assert (x 0 == word_slice (m + 1) w t 0);
    let each (j:nat{j < m}) : Lemma (xs j == word_slice m w q j) =
      assert (x (j + 1) == word_slice (m + 1) w t (j + 1));
      shifted j in
    FStar.Classical.forall_intro each in
  FStar.Classical.impl_intro forward;
  let backward (_:squash (x 0 == t % pow2 w /\ slices_match m w q xs))
    : Lemma (slices_match (m + 1) w t x) =
    let each (j:nat{j < m + 1}) : Lemma (x j == word_slice (m + 1) w t j) =
      if j = 0 then ()
      else (
        let i = j - 1 in
        assert (i < m /\ i + 1 == j);
        assert (xs i == word_slice m w q i);
        shifted i) in
    FStar.Classical.forall_intro each in
  FStar.Classical.impl_intro backward

let rec lemma_bv_concat_equals_slices (n w:pos) (t:BV.bv (word_bits n w)) (x:words n w)
  : Lemma (ensures ((t == concat_words n w x) <==>
                    (forall (j:nat{j < n}). x j == word_slice n w t j)))
          (decreases n) =
  if n = 1 then (
    assert (word_bits n w == w);
    M.small_mod t (pow2 w);
    lemma_low_slice n w t;
    assert (concat_words n w x == x 0 /\ word_slice n w t 0 == t);
    if t = x 0 then (
      let each (j:nat{j < n}) : Lemma (x j == word_slice n w t j) = assert (j == 0) in
      FStar.Classical.forall_intro each)
    else assert (slices_match n w t x ==> x 0 == word_slice n w t 0))
  else (
    let m : pos = n - 1 in
    let width = word_bits m w in
    lemma_succ_bits m w;
    assert (word_bits n w == width + w);
    S.lemma_div_bound width w t;
    let q : BV.bv width = t / pow2 w in
    let xs = higher_words m w x in
    let upper = concat_words m w xs in
    assert (concat_words n w x == BV.bv_concat #width #w upper (x 0));
    assert (concat_words n w x == upper * pow2 w + x 0);
    S.lemma_split_numeral upper (x 0) t (pow2 w);
    assert ((t == concat_words n w x) <==> (upper == q /\ x 0 == t % pow2 w));
    lemma_bv_concat_equals_slices m w q xs;
    lemma_match_step m w t q x)
