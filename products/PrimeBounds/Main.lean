module

public import PrimeBounds.Triple

@[expose] public section

/-! Ranked forms. Finite suprema of empty sets of naturals are zero. -/

namespace PrimeBounds
open Finset
variable {N : ℕ}

def largestPrime (N : ℕ) : ℕ := N.primeFactors.sup id

def secondPrime (N : ℕ) : ℕ := (N.primeFactors.erase (largestPrime N)).sup id

def thirdPrime (N : ℕ) : ℕ :=
  ((N.primeFactors.erase (largestPrime N)).erase (secondPrime N)).sup id

private lemma below_max {T : Finset ℕ} {p : ℕ} (hp : p ∈ T.erase (T.sup id)) :
    p ∈ T ∧ T.sup id ∈ T ∧ p < T.sup id := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  obtain ⟨q,hq,he⟩ := exists_mem_eq_sup T ⟨p,hm⟩ id
  exact ⟨hm,he.symm ▸ hq,lt_of_le_of_ne (le_sup (f:=id) hm) hne⟩

theorem second_prime_bound (h : N.Perfect) (ho : Odd N) :
    secondPrime N ^ 11 ≤ 2^22*N^2 := by
  let T := N.primeFactors.erase (largestPrime N)
  change T.sup id ^ 11 ≤ _
  by_cases ht : T.Nonempty
  · obtain ⟨p,hp,he⟩ := exists_mem_eq_sup T ht id
    obtain ⟨hp',hq,hlt⟩ := below_max hp
    rw [he]
    exact pair_bound h ho hp' hq hlt
  simp [not_nonempty_iff_eq_empty.mp ht]

theorem two_largest_bound (h : N.Perfect) (ho : Odd N) :
    (largestPrime N * secondPrime N)^15 ≤ 2^60*N^7 := by
  let T := N.primeFactors.erase (largestPrime N)
  change (largestPrime N * T.sup id)^15 ≤ _
  by_cases ht : T.Nonempty
  · obtain ⟨p,hp,he⟩ := exists_mem_eq_sup T ht id
    obtain ⟨hp',hq,hlt⟩ := below_max hp
    rw [he,mul_comm]
    exact two_product h ho hp' hq hlt
  simp [not_nonempty_iff_eq_empty.mp ht]

theorem three_largest_bound (h : N.Perfect) (ho : Odd N) :
    (largestPrime N * secondPrime N * thirdPrime N)^9 ≤ 2^48*N^5 := by
  let T := (N.primeFactors.erase (largestPrime N)).erase (secondPrime N)
  change (largestPrime N * secondPrime N * T.sup id)^9 ≤ _
  by_cases ht : T.Nonempty
  · obtain ⟨a,ha,he⟩ := exists_mem_eq_sup T ht id
    obtain ⟨ha',hb,hab⟩ := below_max ha
    obtain ⟨hb',hc,hbc⟩ := below_max hb
    rw [he,show largestPrime N * secondPrime N * id a =
      a * secondPrime N * largestPrime N by simp only [id]; ring]
    exact three_product h ho (mem_of_mem_erase ha') hb' hc hab hbc
  simp [not_nonempty_iff_eq_empty.mp ht]

set_option exponentiation.threshold 512 in
theorem three_largest_sharp (h : N.Perfect) (ho : Odd N) :
    (largestPrime N * secondPrime N * thirdPrime N)^75 ≤ 2^400*N^41 := by
  let T := (N.primeFactors.erase (largestPrime N)).erase (secondPrime N)
  change (largestPrime N * secondPrime N * T.sup id)^75 ≤ _
  by_cases ht : T.Nonempty
  · obtain ⟨a,ha,he⟩ := exists_mem_eq_sup T ht id
    obtain ⟨ha',hb,hab⟩ := below_max ha
    obtain ⟨hb',hc,hbc⟩ := below_max hb
    rw [he,show largestPrime N * secondPrime N * id a =
      a * secondPrime N * largestPrime N by simp only [id]; ring]
    exact three_product_sharp h ho (mem_of_mem_erase ha') hb' hc hab hbc
  simp [not_nonempty_iff_eq_empty.mp ht]

end PrimeBounds
