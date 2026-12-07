module Z3LawBvOrAsConcatOfNonoverlappingSlices

module BV = Z3BvTheory
module S = Z3SortedBv
module U = FStar.UInt
module M = FStar.Math.Lemmas

(* UInt.nth counts from the high end. Right shifting by n moves each
   prefix bit i to i+n; the value of this shift is the high quotient. *)
private let lemma_high_view (m n:pos) (a:BV.bv (m + n)) (i:nat{i < m})
  : Lemma (let w = m + n in
           let q = U.shift_right #w a n in
           q == a / pow2 n /\ U.nth #w q (i + n) == U.nth #w a i) =
  let w = m + n in
  U.shift_right_value_lemma #w a n;
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_right_lemma_1 #w a n));
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_right_lemma_2 #w a n));
  assert (n <= i + n /\ i + n < w /\ (i + n) - n == i)

(* Left shifting by m removes the prefix and aligns the n low bits at
   the front. Words with the same low residue then have the same shift. *)
private let lemma_low_view (m n:pos) (a:BV.bv (m + n)) (i:nat{m <= i /\ i < m + n})
  : Lemma (let w = m + n in
           let s = U.shift_left #w a m in
           s == (a % pow2 n) * pow2 m /\ U.nth #w s (i - m) == U.nth #w a i) =
  let w = m + n in
  M.pow2_multiplication_modulo_lemma_2 a w m;
  M.swap_mul a (pow2 m);
  M.swap_mul (a % pow2 n) (pow2 m);
  U.shift_left_value_lemma #w a m;
  assert (U.shift_left #w a m == (a % pow2 n) * pow2 m);
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_left_lemma_1 #w a m));
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_left_lemma_2 #w a m));
  assert (0 <= i - m /\ i - m < n /\ (i - m) + m == i)

private let lemma_zero_bit (w:pos) (i:nat{i < w})
  : Lemma (U.nth #w 0 i == false) =
  let ones = BV.bvnot #w 0 in
  U.lognot_definition #w 0 i;
  U.logand_definition #w ones 0 i;
  U.logand_lemma_1 #w ones

private let lemma_splice (m n:pos) (x y z:BV.bv (m + n))
  : Lemma (requires x / pow2 n == 0 /\ y % pow2 n == 0 /\
                    z / pow2 n == y / pow2 n /\ z % pow2 n == x % pow2 n)
          (ensures BV.bvor #(m + n) x y == z) =
  let w = m + n in
  let lhs = BV.bvor #w x y in
  M.small_div 0 (pow2 n);
  M.small_mod 0 (pow2 n);
  let same_bit (i:nat{i < w}) : Lemma (U.nth #w lhs i == U.nth #w z i) =
    U.logor_definition #w x y i;
    lemma_zero_bit w i;
    if i < m then (
      lemma_high_view m n x i;
      lemma_high_view m n 0 i;
      assert (U.nth #w x i == false);
      lemma_high_view m n y i;
      lemma_high_view m n z i;
      assert (U.nth #w y i == U.nth #w z i))
    else (
      lemma_low_view m n y i;
      lemma_low_view m n 0 i;
      assert (U.nth #w y i == false);
      lemma_low_view m n x i;
      lemma_low_view m n z i;
      assert (U.nth #w x i == U.nth #w z i)) in
  let lv = U.to_vec #w lhs in
  let zv = U.to_vec #w z in
  let at (i:nat{i < w}) : Lemma (FStar.Seq.index lv i == FStar.Seq.index zv i) = same_bit i in
  FStar.Classical.forall_intro at;
  FStar.Seq.lemma_eq_intro lv zv;
  assert (U.from_vec lv == lhs);
  assert (U.from_vec zv == z)

private let lemma_slices (m n:pos) (a:BV.bv (m + n))
  : Lemma (let w = m + n in
           BV.bv_extract #w (w - 1) n a == a / pow2 n /\
           BV.bv_extract #w (n - 1) 0 a == a % pow2 n) =
  S.lemma_div_bound m n a;
  M.small_mod (a / pow2 n) (pow2 m);
  assert_norm (pow2 0 == 1);
  S.lemma_div_one a

let lemma_bv_or_as_concat_of_nonoverlapping_slices (m n:pos) (x y:BV.bv (m + n))
  : Lemma (requires BV.bv_extract #(m + n) (m + n - 1) n x == BV.bv_of_int #m 0 /\
                    BV.bv_extract #(m + n) (n - 1) 0 y == BV.bv_of_int #n 0)
          (ensures BV.bvor #(m + n) x y ==
                   BV.bv_concat #m #n (BV.bv_extract #(m + n) (m + n - 1) n y)
                                      (BV.bv_extract #(m + n) (n - 1) 0 x)) =
  let w = m + n in
  let high = BV.bv_extract #w (w - 1) n y in
  let low = BV.bv_extract #w (n - 1) 0 x in
  let z = BV.bv_concat #m #n high low in
  M.small_mod 0 (pow2 m);
  M.small_mod 0 (pow2 n);
  lemma_slices m n x;
  lemma_slices m n y;
  assert (z == high * pow2 n + low);
  S.lemma_split_numeral high low z (pow2 n);
  lemma_splice m n x y z
