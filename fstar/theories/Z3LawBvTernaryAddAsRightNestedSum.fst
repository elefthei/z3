module Z3LawBvTernaryAddAsRightNestedSum

module B = Z3BvSyntax
module BV = Z3BvTheory

let lemma_bv_ternary_add_as_right_nested_sum (w:pos) (a x y:BV.bv w)
  : Lemma (B.calculate_nary w B.op_add [a; x; y] ==
           BV.bvadd #w a (BV.bvadd #w x y)) =
  assert (B.calculate_nary w B.op_add [y] == y);
  assert (B.calculate_nary w B.op_add [x; y] == BV.bvadd #w x y)
