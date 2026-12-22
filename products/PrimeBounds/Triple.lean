module

public import PrimeBounds.ThreeGap
public import PrimeBounds.ThreeMixed

@[expose] public section

/-! Product of three distinct prime divisors in increasing order. -/

namespace PrimeBounds
open Finset
variable {N a b c : ℕ}

lemma late_square (h : N.Perfect) (ho : Odd N) (hb : b ∈ N.primeFactors)
    (hc : c ∈ N.primeFactors) (hbc : b < c)
    (h1 : N.factorization b = 1) (h2 : 2 ≤ N.factorization c) :
    c^4*b ≤ 2*N := by
  have pc := Nat.prime_of_mem_primeFactors hc
  have hb0 := (Nat.prime_of_mem_primeFactors hb).pos
  have hc0 := pc.pos
  have hN := h.2
  have hno : ¬ c ∣ b+1 := by
    intro hd
    have := Nat.le_of_dvd (Nat.succ_pos b) hd
    have := odd_factor ho hb
    have := odd_factor ho hc
    omega
  obtain ⟨hT,_,hn,hs,hS⟩ := pair_data h ho hc hb hbc.ne'
  rw [h1,pow_one] at hn
  rw [h1,sigmaPow_one] at hs
  let T := (N.primeFactors.erase c).erase b
  have hm := mass_pos (e:=N.factorization) hT
  have hsp := sums_pos T N.factorization
  have hd := (remove_component pc (i:=N.factorization c) (Y:=b*mass T N.factorization)
    (X:=(b+1)*sums T N.factorization) (hs.trans (congrArg (2*·) hn))).1
  have hx := ((pc.coprime_iff_not_dvd.mpr hno).pow_left _).dvd_of_dvd_mul_left hd
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul,W_pow,Nat.cast_ofNat]
  weigh [Nat.le_of_dvd hsp hx,hS,hn.ge,Nat.pow_le_pow_right hc0 h2]

/-- A uniform exponent 41/75 for three distinct prime divisors. -/
theorem three_product_sharp (h : N.Perfect) (ho : Odd N) (ha : a ∈ N.primeFactors)
    (hb : b ∈ N.primeFactors) (hc : c ∈ N.primeFactors) (hab : a < b) (hbc : b < c) :
    (a*b*c)^75 ≤ 2^400*N^41 := by
  have hN := h.2
  have pa := Nat.prime_of_mem_primeFactors ha
  have pb := Nat.prime_of_mem_primeFactors hb
  have pc := Nat.prime_of_mem_primeFactors hc
  have ha0 := pa.pos
  have hb0 := pb.pos
  have hc0 := pc.pos
  have ea := exp_pos h ha
  have eb := exp_pos h hb
  have ec := exp_pos h hc
  have hD := two_product h ho hb hc hbc
  have hc' := mem_erase.mpr ⟨hbc.ne',hc⟩
  have ha' := mem_erase.mpr ⟨(hab.trans hbc).ne,mem_erase.mpr ⟨hab.ne,ha⟩⟩
  let T := ((N.primeFactors.erase b).erase c).erase a
  have hT : ∀ r ∈ T, Nat.Prime r := fun _ hr =>
    Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hr)))
  have hR := mass_pos (e:=N.factorization) hT
  obtain ⟨hn,he⟩ := identities h
  rw [mass_split hb,mass_split hc',mass_split ha'] at hn
  rw [sums_split hb,sums_split hc',sums_split ha'] at he
  obtain ⟨hg,hS⟩ := three_rest (j:=N.factorization b) (k:=N.factorization c) (S:=sums T N.factorization)
    pa pb pc hab hbc ea hR (he.trans (congrArg (2 * ·) hn))
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul,W_pow,Nat.cast_ofNat]
  by_cases h2 : 2 ≤ N.factorization c
  · have hc2 := Nat.pow_le_pow_right hc0 h2
    by_cases h2b : 2 ≤ N.factorization b
    · weigh [hn.ge,hg,Nat.le_self_pow ea.ne' a,Nat.pow_le_pow_right hb0 h2b,hc2,
        (show 1 ≤ N from hN)]
    have h1b : N.factorization b = 1 := by omega
    have ha2 : 2 ≤ N.factorization a := by
      have := even_other h ho ha hb hab.ne h1b
      omega
    rw [h1b,pow_one] at hn
    weigh [hn.ge,hg,Nat.pow_le_pow_right ha0 ha2,hc2,late_square h ho hb hc hbc h1b h2,
      pair_bound h ho hb hc hbc,(show 1 ≤ N from hN)]
  have h1c : N.factorization c = 1 := by omega
  rw [h1c,pow_one] at hn
  have hia := even_other h ho ha hc (hab.trans hbc).ne h1c
  have hib := even_other h ho hb hc hbc.ne h1c
  by_cases h22 : N.factorization a = 2 ∧ N.factorization b = 2
  · obtain ⟨h2a,h2b⟩ := h22
    rw [h2a,h2b] at hn
    rw [h2a,h2b,h1c,sigmaPow_two,sigmaPow_two,sigmaPow_one] at he
    have hodd : ∀ r ∈ T, Odd r := fun _ hr =>
      Nat.odd_iff.mpr (odd_factor ho (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hr))))
    have ht := triple_mixed ho pa pb pc (odd_factor ho hb) (odd_factor ho hc) hab hbc hT hodd hn he hS
    linarith only [ht,W_nonneg 2,W_nonneg N]
  have h4 : a^4*b^2 ≤ a^N.factorization a*b^N.factorization b := by
    rcases hia with h2a|h4a
    · have h4b : 4 ≤ N.factorization b := by omega
      rw [h2a]
      calc
        _ = a^2*b^2*a^2 := by ring
        _ ≤ a^2*b^2*b^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le 2)
        _ = a^2*b^4 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 h4b)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right ha0 h4a)
      (Nat.pow_le_pow_right hb0 (by omega : 2 ≤ N.factorization b))
  weigh [hn.ge,hg,hD,h4,prime_cube h ho hc,(show 1 ≤ N from hN)]

/-- A smaller multiplier at exponent 5/9. -/
theorem three_product (h : N.Perfect) (ho : Odd N) (ha : a ∈ N.primeFactors)
    (hb : b ∈ N.primeFactors) (hc : c ∈ N.primeFactors) (hab : a < b) (hbc : b < c) :
    (a*b*c)^9 ≤ 2^48*N^5 := by
  have hN := h.2
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_pow,W_mul,Nat.cast_ofNat]
  weigh [three_product_sharp h ho ha hb hc hab hbc,(show 1 ≤ N from hN)]

end PrimeBounds
