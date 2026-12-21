module

public import PrimeBounds.Cases

/-! An upper bound for the second largest distinct prime divisor. -/

@[expose] public section

namespace PrimeBounds
open OpnRadical Finset
variable {N p q w : ℕ}

private lemma identities (h : N.Perfect) :
    N = mass N.primeFactors N.factorization ∧
    sums N.primeFactors N.factorization = 2*N := by
  have h0 := h.2.ne'
  have hf := Nat.prod_factorization_pow_eq_self h0
  rw [Finsupp.prod, Nat.support_factorization] at hf
  refine ⟨hf.symm, ?_⟩
  rw [sums, prod_sigmaPow_eq_sigma h0, ArithmeticFunction.sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h

private lemma odd_factor (ho : Odd N) (hp : p ∈ N.primeFactors) : p % 2 = 1 := by
  have ht : ¬ 2 ∣ N := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr ho
  have hn : p ≠ 2 := fun he => ht (he ▸ Nat.dvd_of_mem_primeFactors hp)
  exact Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hn)

private lemma rest (h : N.Perfect) (hp : p ∈ N.primeFactors) :
    let e : ℕ → ℕ := N.factorization
    let T := N.primeFactors.erase p
    N = p^(e p) * mass T e ∧ p^(e p) ∣ sums T e ∧
      sigmaPow p (e p) ∣ 2 * mass T e ∧ sums T e ≤ 2 * mass T e := by
  obtain ⟨hm,hs⟩ := identities h
  rw [mass_split hp] at hm
  rw [sums_split hp] at hs
  conv_rhs at hs => rw [hm]
  exact ⟨hm, remove_component (Nat.prime_of_mem_primeFactors hp) hs⟩

private lemma high (h : N.Perfect) (hp : p ∈ N.primeFactors)
    (he : 3 ≤ N.factorization p) (hw : w ≤ p) :
    11 * W w ≤ 22 * W 2 + 2 * W N := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp0 := hpp.pos
  have hT : ∀ r ∈ N.primeFactors.erase p, Nat.Prime r :=
    fun r hr => Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr)
  have hR := mass_pos (e := N.factorization) hT
  have hS := sums_pos (N.primeFactors.erase p) N.factorization
  obtain ⟨hm,hd,_,hb⟩ := rest h hp
  have hx := Nat.pow_le_pow_right hp0 he
  weigh [hw, hx, hm.ge, Nat.le_of_dvd hS hd, hb, hpp.one_lt.le]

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
  have ep := pp.factorization_pos_of_dvd hN.ne' (Nat.dvd_of_mem_primeFactors hp)
  have eq := pq.factorization_pos_of_dvd hN.ne' (Nat.dvd_of_mem_primeFactors hq)
  have either : 2 ≤ N.factorization p ∨ 2 ≤ N.factorization q := by
    obtain ⟨r,_,_,_,hrest⟩ := euler_odd_perfect h ho
    by_cases heq : p = r
    · exact Or.inr (hrest q (mem_erase.mpr ⟨by omega, hq⟩)).2
    exact Or.inl (hrest p (mem_erase.mpr ⟨heq, hp⟩)).2
  have hmem := mem_erase.mpr ⟨hlt.ne', hq⟩
  let T := (N.primeFactors.erase p).erase q
  have hT : ∀ r ∈ T, Nat.Prime r :=
    fun r hr => Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hr))
  have hodd : ∀ r ∈ T, Odd r := fun r hr =>
    Nat.odd_iff.mpr (odd_factor ho (mem_of_mem_erase (mem_of_mem_erase hr)))
  obtain ⟨hm,_,_,hb⟩ := rest h hp
  have hs := (identities h).2
  rw [sums_split hp, sums_split hmem] at hs
  rw [mass_split hmem] at hm
  rw [mass_split hmem, sums_split hmem] at hb
  have hb' : sums T N.factorization ≤ 2*mass T N.factorization := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pq.pos (n := N.factorization q))
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_right _ (pow_le_sigma q _)).trans hb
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

/-- The maximum remaining after removing the largest distinct prime. Empty maxima are zero. -/
def secondPrime (N : ℕ) : ℕ := (N.primeFactors.erase (N.primeFactors.sup id)).sup id

theorem second_prime_bound (h : N.Perfect) (ho : Odd N) :
    secondPrime N ^ 11 ≤ 2^22*N^2 := by
  unfold secondPrime
  let T := N.primeFactors.erase (N.primeFactors.sup id)
  by_cases ht : T.Nonempty
  · obtain ⟨p,hp,hmax⟩ := exists_mem_eq_sup T ht id
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    obtain ⟨q,hq,hqmax⟩ := exists_mem_eq_sup N.primeFactors ⟨p,hp'⟩ id
    have hle := le_sup (f := id) hp'
    rw [hqmax] at hne hle
    rw [hmax]
    exact pair_bound h ho hp' hq (lt_of_le_of_ne hle hne)
  · change T.sup id ^ 11 ≤ _
    simp [not_nonempty_iff_eq_empty.mp ht]

end PrimeBounds
