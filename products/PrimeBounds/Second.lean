module

public import PrimeBounds.Components

@[expose] public section

/-! An upper bound for the second largest distinct prime divisor. -/

namespace PrimeBounds
open Finset
variable {N p q w : ℕ}

lemma high (h : N.Perfect) (hp : p ∈ N.primeFactors)
    (he : 3 ≤ N.factorization p) (hw : w ≤ p) :
    11 * W w ≤ 22 * W 2 + 2 * W N := by
  have hN := h.2
  weigh [hw,component_bound h hp he,(show 1 ≤ N from hN)]

/-- Uniformly for any two prime divisors in increasing order. -/
theorem pair_bound (h : N.Perfect) (ho : Odd N) (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hlt : p < q) : p^11 ≤ 2^22*N^2 := by
  have hN := h.2
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul, W_pow, Nat.cast_ofNat]
  by_cases he : 3 ≤ N.factorization p
  · exact high h hp he le_rfl
  by_cases hf : 3 ≤ N.factorization q
  · exact high h hq hf hlt.le
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  have ep := exp_pos h hp
  have eq := exp_pos h hq
  have either : 2 ≤ N.factorization p ∨ 2 ≤ N.factorization q := by
    obtain ⟨r,_,_,_,hrest⟩ := euler_odd_perfect h ho
    by_cases heq : p = r
    · exact Or.inr (hrest q (mem_erase.mpr ⟨by omega, hq⟩)).2
    exact Or.inl (hrest p (mem_erase.mpr ⟨heq, hp⟩)).2
  obtain ⟨hT,hodd,hm,hs,hb'⟩ := pair_data h ho hp hq hlt.ne
  have hop := odd_factor ho hp
  have hoq := odd_factor ho hq
  rcases (show N.factorization p = 1 ∨ N.factorization p = 2 by omega) with h1|h2
  · have hq2 : N.factorization q = 2 := by omega
    rw [h1, hq2, pow_one, mul_left_comm] at hm
    rw [h1, hq2, sigmaPow_one, sigmaPow_two, mul_left_comm] at hs
    exact mixed_case ho pp.pos pq pp hlt.ne' hoq hop hlt.le le_rfl hT hodd hm hs hb'
  rcases (show N.factorization q = 1 ∨ N.factorization q = 2 by omega) with h1|h3
  · rw [h2, h1, pow_one] at hm
    rw [h2, h1, sigmaPow_one, sigmaPow_two] at hs
    exact mixed_case ho pp.pos pp pq hlt.ne hop hoq le_rfl hlt.le hT hodd hm hs hb'
  rw [h2, h3] at hm
  rw [h2, h3, sigmaPow_two, sigmaPow_two] at hs
  exact square_case pp pq hlt le_rfl (mass_pos hT) (sums_pos _ _) hb' hm hs

end PrimeBounds
