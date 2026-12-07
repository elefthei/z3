module Z3LawBvOrHighOnesMask

module BV = Z3BvTheory
module S = Z3SortedBv
module U = FStar.UInt
module M = FStar.Math.Lemmas

(* UInt's numbered shift laws describe the retained and padded positions.
   Instantiate their index-wise specifications to recover the bit of the
   input at the retained position. UInt.nth counts from the high end. *)
private let lemma_right_retained (w:pos) (k:pos{k < w}) (a:BV.bv w) (i:nat{i < w - k})
  : Lemma (U.nth #w (U.shift_right #w a k) (i + k) == U.nth #w a i) =
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_right_lemma_1 #w a k));
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_right_lemma_2 #w a k));
  assert (k <= i + k /\ i + k < w /\ (i + k) - k == i)

private let lemma_prefix_bit (w:pos) (k:pos{k < w}) (a b:BV.bv w) (i:nat{i < w - k})
  : Lemma (requires a / pow2 k == b / pow2 k)
          (ensures U.nth #w a i == U.nth #w b i) =
  U.shift_right_value_lemma #w a k;
  U.shift_right_value_lemma #w b k;
  assert (U.shift_right #w a k == U.shift_right #w b k);
  lemma_right_retained w k a i;
  lemma_right_retained w k b i

private let lemma_align_suffix (w:pos) (k:pos{k < w}) (a:BV.bv w)
  : Lemma (U.shift_left #w a (w - k) == (a % pow2 k) * pow2 (w - k)) =
  let h = w - k in
  M.pow2_multiplication_modulo_lemma_2 a w h;
  M.swap_mul a (pow2 h);
  M.swap_mul (a % pow2 k) (pow2 h);
  U.shift_left_value_lemma #w a h

private let lemma_left_retained (w:pos) (h:pos{h < w}) (a:BV.bv w) (i:nat{h <= i /\ i < w})
  : Lemma (U.nth #w (U.shift_left #w a h) (i - h) == U.nth #w a i) =
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_left_lemma_1 #w a h));
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_left_lemma_2 #w a h));
  assert (0 <= i - h /\ i - h < w - h /\ (i - h) + h == i)

(* A left shift by w-k discards the prefix and moves suffix bit i to
   position i-(w-k). Thus equal low residues give equal suffix bits. *)
private let lemma_suffix_bit (w:pos) (k:pos{k < w}) (a b:BV.bv w)
    (i:nat{w - k <= i /\ i < w})
  : Lemma (requires a % pow2 k == b % pow2 k)
          (ensures U.nth #w a i == U.nth #w b i) =
  let h = w - k in
  lemma_align_suffix w k a;
  lemma_align_suffix w k b;
  assert (U.shift_left #w a h == U.shift_left #w b h);
  lemma_left_retained w h a i;
  lemma_left_retained w h b i

private let lemma_zero_bit (w:pos) (i:nat{i < w})
  : Lemma (U.nth #w 0 i == false) =
  let ones = BV.bvnot #w 0 in
  U.lognot_definition #w 0 i;
  U.logand_definition #w ones 0 i;
  U.logand_lemma_1 #w ones

private let lemma_low_extract_residue (w:pos) (k:pos{k < w}) (x:BV.bv w)
  : Lemma (BV.bv_extract #w (k - 1) 0 x == x % pow2 k) =
  assert ((k - 1) - 0 + 1 == k);
  assert_norm (pow2 0 == 1);
  S.lemma_div_one x

let lemma_bv_or_high_ones_mask (w:pos) (k:pos{k < w}) (x:BV.bv w)
  : Lemma (BV.bvor #w x (BV.bv_of_int #w (pow2 w - pow2 k)) ==
           BV.bv_concat #(w - k) #k (BV.bv_of_int #(w - k) (pow2 (w - k) - 1))
                                    (BV.bv_extract #w (k - 1) 0 x)) =
  let h = w - k in
  let p = pow2 k in
  let q = pow2 h in
  let mask = BV.bv_of_int #w (pow2 w - p) in
  let all = BV.bvnot #w 0 in
  let high = BV.bv_of_int #h (q - 1) in
  let low = BV.bv_extract #w (k - 1) 0 x in
  let lhs = BV.bvor #w x mask in
  let rhs = BV.bv_concat #h #k high low in
  M.pow2_plus h k;
  M.lemma_mult_le_right p 1 q;
  assert (p <= pow2 w /\ q * p == pow2 w);
  M.small_mod (pow2 w - p) (pow2 w);
  M.small_mod (q - 1) q;
  M.distributivity_sub_left q 1 p;
  assert (mask == (q - 1) * p /\ high == q - 1);
  lemma_low_extract_residue w k x;
  S.lemma_not_number w 0;
  assert (all == (q - 1) * p + (p - 1));
  assert (rhs == (q - 1) * p + low);
  S.lemma_split_numeral (q - 1) 0 mask p;
  S.lemma_split_numeral (q - 1) (p - 1) all p;
  S.lemma_split_numeral (q - 1) low rhs p;
  M.small_mod 0 p;
  let same_bit (i:nat{i < w}) : Lemma (U.nth #w lhs i == U.nth #w rhs i) =
    U.logor_definition #w x mask i;
    lemma_zero_bit w i;
    if i < h then (
      lemma_prefix_bit w k mask all i;
      lemma_prefix_bit w k rhs all i;
      U.lognot_definition #w 0 i)
    else (
      lemma_suffix_bit w k mask 0 i;
      lemma_suffix_bit w k rhs x i) in
  let lv = U.to_vec #w lhs in
  let rv = U.to_vec #w rhs in
  let at (i:nat{i < w}) : Lemma (FStar.Seq.index lv i == FStar.Seq.index rv i) = same_bit i in
  FStar.Classical.forall_intro at;
  FStar.Seq.lemma_eq_intro lv rv;
  assert (U.from_vec lv == lhs);
  assert (U.from_vec rv == rhs)
