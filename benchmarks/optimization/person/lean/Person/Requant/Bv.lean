import Person.Requant.Tokens

namespace Person.Requant.Bv
export NoCompiler.Tactic.SignedProduct (prod_facts neg_one_mul two_mul)
end Person.Requant.Bv

macro "rq_bv" : tactic => `(tactic| signed_product_bv 12)
