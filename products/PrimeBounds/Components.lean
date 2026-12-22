module

public import PrimeBounds.Cases

@[expose] public section

/-! Perfect-number identities after removing one or two prime powers. -/

namespace PrimeBounds
open Finset
variable {N p q j : ℕ}

lemma identities (h : N.Perfect) :
    N = mass N.primeFactors N.factorization ∧
    sums N.primeFactors N.factorization = 2*N := by
  have h0 := h.2.ne'
  have hf := Nat.prod_factorization_pow_eq_self h0
  rw [Finsupp.prod, Nat.support_factorization] at hf
  refine ⟨hf.symm, ?_⟩
  rw [sums, prod_sigmaPow_eq_sigma h0, ArithmeticFunction.sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h

lemma odd_factor (ho : Odd N) (hp : p ∈ N.primeFactors) : p % 2 = 1 := by
  have ht : ¬ 2 ∣ N := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr ho
  have hn : p ≠ 2 := fun he => ht (he ▸ Nat.dvd_of_mem_primeFactors hp)
  exact Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hn)

lemma rest (h : N.Perfect) (hp : p ∈ N.primeFactors) :
    let e : ℕ → ℕ := N.factorization
    let T := N.primeFactors.erase p
    N = p^(e p) * mass T e ∧ p^(e p) ∣ sums T e ∧
      sigmaPow p (e p) ∣ 2 * mass T e ∧ sums T e ≤ 2 * mass T e := by
  obtain ⟨hm,hs⟩ := identities h
  rw [mass_split hp] at hm
  rw [sums_split hp] at hs
  conv_rhs at hs => rw [hm]
  exact ⟨hm, remove_component (Nat.prime_of_mem_primeFactors hp) hs⟩

lemma exp_pos (h : N.Perfect) (hp : p ∈ N.primeFactors) : 0 < N.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd h.2.ne'
    (Nat.dvd_of_mem_primeFactors hp)

lemma even_other (h : N.Perfect) (ho : Odd N) (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hne : p ≠ q) (he : N.factorization q = 1) :
    N.factorization p = 2 ∨ 4 ≤ N.factorization p := by
  obtain ⟨z,_,_,_,hz⟩ := euler_odd_perfect h ho
  have hqz : q = z := by
    by_contra hn
    have := (hz q (mem_erase.mpr ⟨hn,hq⟩)).2
    omega
  obtain ⟨⟨k,hk⟩,hl⟩ := hz p (mem_erase.mpr ⟨by omega,hp⟩)
  omega

lemma component_bound (h : N.Perfect) (hp : p ∈ N.primeFactors)
    (he : j ≤ N.factorization p) : (p^j)^2 ≤ 2*N := by
  obtain ⟨hn,hd,_,hb⟩ := rest h hp
  have h1 := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos he
  have h2 := (Nat.le_of_dvd (sums_pos _ _) hd).trans hb
  rw [hn,sq,mul_left_comm 2]
  exact Nat.mul_le_mul h1 (h1.trans h2)

lemma pair_data (h : N.Perfect) (ho : Odd N) (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hne : p ≠ q) :
    let e : ℕ → ℕ := N.factorization
    let T := (N.primeFactors.erase p).erase q
    (∀ r ∈ T, Nat.Prime r) ∧ (∀ r ∈ T, Odd r) ∧
    N = p^(e p)*(q^(e q)*mass T e) ∧
    sigmaPow p (e p)*(sigmaPow q (e q)*sums T e) = 2*N ∧
    sums T e ≤ 2*mass T e := by
  have pq := Nat.prime_of_mem_primeFactors hq
  have hmem := mem_erase.mpr ⟨hne.symm, hq⟩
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
  exact ⟨hT,hodd,hm,hs,hb'⟩

end PrimeBounds
