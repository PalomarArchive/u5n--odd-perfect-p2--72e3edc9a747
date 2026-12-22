module

public import PrimeBounds.Main

@[expose] public section

namespace PrimeBounds

/-- Any two distinct prime factors, given in increasing order. -/
theorem product_pair {N p q : ℕ} (h : N.Perfect) (ho : Odd N) (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hlt : p < q) : (p*q)^15 ≤ 2^60*N^7 :=
  two_product h ho hp hq hlt

/-- Any three distinct prime factors, given in increasing order. -/
theorem product_triple {N a b c : ℕ} (h : N.Perfect) (ho : Odd N)
    (ha : a ∈ N.primeFactors) (hb : b ∈ N.primeFactors) (hc : c ∈ N.primeFactors)
    (hab : a < b) (hbc : b < c) : (a*b*c)^75 ≤ 2^400*N^41 :=
  three_product_sharp h ho ha hb hc hab hbc

end PrimeBounds
