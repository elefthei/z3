module Z3LawBvDisjointAddAsOr

module BV = Z3BvTheory
module S = Z3SortedBv
module U = FStar.UInt
module M = FStar.Math.Lemmas

private let lemma_zero_bit (w:pos) (i:nat{i < w})
  : Lemma (U.nth #w 0 i == false) =
  let ones = BV.bvnot #w 0 in
  U.lognot_definition #w 0 i;
  U.logand_definition #w ones 0 i;
  U.logand_lemma_1 #w ones

(* UInt indexes from the high end. Shifting the last bit to the front
   both isolates it numerically and preserves its Boolean value. *)
private let lemma_align_last (w:pos{1 < w}) (x:BV.bv w)
  : Lemma (let h = w - 1 in
           let s = U.shift_left #w x h in
           s == (x % 2) * pow2 h /\ U.nth #w s 0 == U.nth #w x h) =
  let h = w - 1 in
  assert_norm (pow2 1 == 2);
  M.pow2_multiplication_modulo_lemma_2 x w h;
  M.swap_mul x (pow2 h);
  M.swap_mul (x % 2) (pow2 h);
  U.shift_left_value_lemma #w x h;
  assert (U.shift_left #w x h == (x % 2) * pow2 h);
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_left_lemma_1 #w x h));
  FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_left_lemma_2 #w x h))

private let lemma_same_last (w:pos) (x y:BV.bv w)
  : Lemma (requires x % 2 == y % 2)
          (ensures U.nth #w x (w - 1) == U.nth #w y (w - 1)) =
  if w = 1 then (
    assert_norm (pow2 1 == 2);
    M.small_mod x 2;
    M.small_mod y 2)
  else (
    lemma_align_last w x;
    lemma_align_last w y;
    assert (U.shift_left #w x (w - 1) == U.shift_left #w y (w - 1)))

private let lemma_last_digit (w:pos) (x:BV.bv w)
  : Lemma (U.nth #w x (w - 1) == (x % 2 <> 0)) =
  lemma_zero_bit w (w - 1);
  if x % 2 = 0 then (
    M.small_mod 0 2;
    lemma_same_last w x 0)
  else (
    let ones = BV.bvnot #w 0 in
    S.lemma_not_number w 0;
    M.pow2_plus (w - 1) 1;
    assert_norm (pow2 1 == 2);
    assert (ones == 1 + (pow2 (w - 1) - 1) * 2);
    M.lemma_mod_plus 1 (pow2 (w - 1) - 1) 2;
    M.small_mod 1 2;
    assert (ones % 2 == 1 /\ x % 2 == 1);
    lemma_same_last w x ones;
    U.lognot_definition #w 0 (w - 1))

private let weight (b:bool) : int = if b then 1 else 0

(* Recover the quotient starting at bit j from its low digit and the
   quotient starting at j+1. *)
private let lemma_digit_step (w:pos) (x:BV.bv w) (j:nat{j < w})
  : Lemma (weight (U.nth #w x (w - 1 - j)) + 2 * (x / pow2 (j + 1)) == x / pow2 j) =
  let i = w - 1 - j in
  (if j = 0 then (
    assert_norm (pow2 0 == 1);
    S.lemma_div_one x;
    lemma_last_digit w x)
   else (
    let q = U.shift_right #w x j in
    U.shift_right_value_lemma #w x j;
    assert (q == x / pow2 j);
    lemma_last_digit w q;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_right_lemma_1 #w x j));
    FStar.Classical.forall_intro (FStar.Classical.move_requires (U.shift_right_lemma_2 #w x j));
    assert (U.nth #w q (w - 1) == U.nth #w x i)));
  S.lemma_projection_step x j (U.nth #w x i) (x / pow2 (j + 1))

private let lemma_disjoint_digits (a b:bool)
  : Lemma (requires not (a && b)) (ensures weight (a || b) == weight a + weight b) =
  if a then () else ()

private let lemma_or_digit_weight (w:pos) (x y:BV.bv w) (i:nat{i < w})
  : Lemma (requires BV.bvand #w x y == 0)
          (ensures weight (U.nth #w (BV.bvor #w x y) i) ==
                   weight (U.nth #w x i) + weight (U.nth #w y i)) =
  lemma_zero_bit w i;
  U.logand_definition #w x y i;
  U.logor_definition #w x y i;
  lemma_disjoint_digits (U.nth #w x i) (U.nth #w y i)

(* Combine the three digit decompositions using just integer arithmetic. *)
private let lemma_extend_sum (dx dy dz:int) (hx hy hz:int) (qx qy qz:int)
  : Lemma (requires dz == dx + dy /\ hz == hx + hy /\
                    dx + 2 * hx == qx /\ dy + 2 * hy == qy /\ dz + 2 * hz == qz)
          (ensures qz == qx + qy) =
  assert (2 * hz == 2 * hx + 2 * hy)

private let rec lemma_quotient_sum (w:pos) (x y:BV.bv w) (j:nat{j <= w})
  : Lemma (requires BV.bvand #w x y == 0)
          (ensures (BV.bvor #w x y) / pow2 j == x / pow2 j + y / pow2 j)
          (decreases (w - j)) =
  let z = BV.bvor #w x y in
  if j = w then (
    M.small_div x (pow2 w);
    M.small_div y (pow2 w);
    M.small_div z (pow2 w))
  else (
    lemma_quotient_sum w x y (j + 1);
    let i = w - 1 - j in
    let p = pow2 j in
    let next_p = pow2 (j + 1) in
    lemma_or_digit_weight w x y i;
    lemma_digit_step w x j;
    lemma_digit_step w y j;
    lemma_digit_step w z j;
    lemma_extend_sum (weight (U.nth #w x i)) (weight (U.nth #w y i)) (weight (U.nth #w z i))
      (x / next_p) (y / next_p) (z / next_p) (x / p) (y / p) (z / p))

let lemma_bv_disjoint_add_as_or (w:pos) (x y:BV.bv w)
  : Lemma (requires BV.bvand #w x y == BV.bv_of_int #w 0)
          (ensures BV.bvadd #w x y == BV.bvor #w x y) =
  M.small_mod 0 (pow2 w);
  lemma_quotient_sum w x y 0;
  assert_norm (pow2 0 == 1);
  let z = BV.bvor #w x y in
  S.lemma_div_one x;
  S.lemma_div_one y;
  S.lemma_div_one z;
  assert ((z <: int) == x + y);
  M.small_mod z (pow2 w)
