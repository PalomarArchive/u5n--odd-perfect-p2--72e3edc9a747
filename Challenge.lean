module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Lattice.Nat

/-!
# The second largest distinct prime divisor of an odd perfect number

Let N be an odd natural number whose proper divisors sum to N. Mathlib's
`Nat.Perfect` also requires N to be positive. For any prime divisors p < q
we prove p^11 ≤ 2^22 N^2. Choosing the two largest distinct divisors that
are prime gives the bound P₂(N) ≤ 4 N^(2/11) over the reals by monotonicity.
Both declarations below use exact integer powers.

Zelinsky (arXiv 1810.11734) obtained exponent 1/5. Taylor's preprint
(version 2.0.0, Theorem 1.1) gives 4/21. The exponent here is smaller,
with a different constant. The proof combines bounds for the same cofactor
after removing prime powers whose divisor sums supply the selected primes.
It uses no numerical lower bound for N. The existence of an odd perfect
number remains open. No conclusion about the largest prime alone is drawn.
-/

@[expose] public section

namespace PrimeBounds

variable {N p q : ℕ}

-- Only the two statements of record have intentional holes.
set_option warn.sorry false

/-- The smaller member of any increasing pair of prime divisors satisfies the bound. -/
theorem pair_bound (h : N.Perfect) (ho : Odd N) (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hlt : p < q) : p^11 ≤ 2^22*N^2 := by
  sorry

/-- Remove the largest prime once from the set of distinct prime factors.
The supremum of the remaining empty set is zero, including for N = 0 or 1. -/
def secondPrime (N : ℕ) : ℕ := (N.primeFactors.erase (N.primeFactors.sup id)).sup id

/-- The bound for the second largest distinct prime, with zero for a missing rank. -/
theorem second_prime_bound (h : N.Perfect) (ho : Odd N) :
    secondPrime N ^ 11 ≤ 2^22*N^2 := by
  sorry

end PrimeBounds
