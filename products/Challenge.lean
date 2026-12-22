module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Products of two and three prime divisors of an odd perfect number

A perfect number is a positive integer equal to the sum of its proper
divisors. Select any two or three distinct prime divisors of an odd perfect
number N. We bound their product with exponents 7/15 and 41/75, respectively.
The statements use natural number powers. Choosing the largest divisors
that are prime gives the ranked versions. No existence assumption beyond
the displayed hypotheses, numerical lower bound on N, or conjecture is used.

Taylor's Theorems 1.2 and 1.4 (Zenodo 24944828) give comparison exponents
12/25 and 14/25. The proof revisits the case in which a linear prime c
divides b^2 + b + 1. It keeps the quotient u and works modulo b^2 + b + 1 + u.
For the triple, a second reduction handles a prime square on a return path.
Details, including the relationship to earlier work, are in the paper.
-/

@[expose] public section

namespace PrimeBounds

-- Comparator's two statement slots. The solution does not import this module.
set_option warn.sorry false

/-- Any two distinct prime factors, given in increasing order. -/
theorem product_pair {N p q : ℕ} (h : N.Perfect) (ho : Odd N) (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hlt : p < q) : (p*q)^15 ≤ 2^60*N^7 :=
  by sorry

/-- Any three distinct prime factors, given in increasing order. -/
theorem product_triple {N a b c : ℕ} (h : N.Perfect) (ho : Odd N)
    (ha : a ∈ N.primeFactors) (hb : b ∈ N.primeFactors) (hc : c ∈ N.primeFactors)
    (hab : a < b) (hbc : b < c) : (a*b*c)^75 ≤ 2^400*N^41 :=
  by sorry

end PrimeBounds
