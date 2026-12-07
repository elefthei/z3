module Z3LawBvAddCommutative

module BV = Z3BvTheory

let lemma_bv_add_commutative (w:pos) (x y:BV.bv w)
  : Lemma (BV.bvadd #w x y == BV.bvadd #w y x) =
  let p = pow2 w in
  assert (BV.bvadd #w x y == (x + y) % p);
  assert (BV.bvadd #w y x == (y + x) % p);
  assert (x + y == y + x)
