module

public import PrimeBounds.Local

/-! A cubic bound when the removed divisor is a root of the third cyclotomic
polynomial modulo the target value. -/

@[expose] public section

namespace PrimeBounds
open OpnRadical

/-- The exceptional fifth power. Expanding at s = 1 gives two digits of a
modulo powers of s-1. -/
private lemma fifth {s a : ℕ} (hs : 2 ≤ s) (ha : 0 < a)
    (he : s^5 + (s-1)*a = 1 + ((s-1)*a)^2) (hl : s^3 ≤ a^2) :
    s^2 ≤ 64*a := by
  by_contra! h
  have hlarge : 64*s < a := by
    apply Nat.lt_of_mul_lt_mul_right (a := a)
    nlinarith only [Nat.mul_lt_mul_of_pos_right h (show 0 < s by omega), hl]
  let x := s-1
  have hx : 0 < x := by unfold x; omega
  have hx1 : s = x+1 := by unfold x; omega
  change s^5 + x*a = 1+(x*a)^2 at he
  rw [hx1] at he h
  have h1 : a + 5 + 10*x + 10*x^2 + 5*x^3 + x^4 = x*a^2 := by
    apply Nat.eq_of_mul_eq_mul_left hx
    nlinarith only [he]
  have hd : x^2 ∣ a + 5 - 15*x := by
    zify [show 15*x ≤ a+5 by omega] at h1 ⊢
    refine ⟨((a:ℤ)^2 - 10 - 10*x - 5*x^2 - x^3)*(a-5) - 10 - 5*x - x^2, ?_⟩
    linear_combination (1 + x*(a-5) : ℤ)*h1
  have hu := Nat.le_of_dvd (show 0 < a+5-15*x by omega) hd
  have hux : x^2 + 15*x ≤ a+5 := by omega
  nlinarith only [hux,h,hx]

private lemma power_bound {s a j v : ℕ} (hs : 2 ≤ s) (ha : 0 < a) (hj : 4 ≤ j)
    (he : s^j*v + (s-1)*a = 1 + ((s-1)*a)^2) : s^j ≤ 2^6*a^3 := by
  have hs0 : 0 < s := by omega
  let A := (s-1)*a
  change s^j*v + A = 1+A^2 at he
  have hA : 1 ≤ A := Nat.mul_pos (by omega) ha
  have hv : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega, mul_zero] at he
    nlinarith
  have hu : s^j*v ≤ s^2*a^2 := by
    have hA' : A ≤ s*a := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [← mul_pow]
    exact le_trans (by omega : s^j*v ≤ A^2) (Nat.pow_le_pow_left hA' _)
  have hg := le_trans (Nat.le_mul_of_pos_right (s^j) hv) hu
  by_contra! h
  have hsmall : 64*a < s^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := a^2)
    nlinarith only [hg,h]
  have hj6 : j < 6 := by
    by_contra! h6
    have hz := (Nat.pow_le_pow_right hs0 h6).trans hg
    have ha' : a < s^2 := by omega
    nlinarith only [hz, Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left ha' (by decide : 2 ≠ 0))
      (show 0 < s^2 by positivity)]
  have hsa : s ≤ a := by
    by_contra! hlt
    have hz := (Nat.pow_le_pow_right hs0 hj).trans hg
    nlinarith only [hz, Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0))
      (show 0 < s^2 by positivity)]
  have hv1 : v = 1 := by
    by_contra hne
    have hx : 1 ≡ s [MOD s-1] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
    have hy : A ≡ 0 [MOD s-1] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hmod := (((hx.pow j).mul_right v).add hy.symm)
    rw [he] at hmod
    have hm : v ≡ 1 [MOD s-1] := by simpa using hmod.trans ((hy.pow 2).add_left 1)
    have hd := (Nat.modEq_iff_dvd' (by omega)).mp hm.symm
    have hsv : s ≤ v := by have := Nat.le_of_dvd (show 0 < v-1 by omega) hd; omega
    have hz : s^j ≤ s*a^2 := by
      apply Nat.le_of_mul_le_mul_right _ hs0
      exact (Nat.mul_le_mul_left _ hsv).trans (hu.trans_eq (by ring))
    nlinarith only [hz,h,Nat.mul_le_mul_right (a^2) hsa,Nat.zero_le (a^3)]
  rw [hv1, mul_one] at he
  rcases (show j = 4 ∨ j = 5 by omega) with rfl|rfl
  · by_cases ht : A ≤ s^2
    · have hbig : 2 ≤ A := Nat.mul_le_mul (show 2 ≤ s-1 by nlinarith) ha
      nlinarith only [he,Nat.pow_le_pow_left ht 2,hbig]
    · have hlt : s^2 + 1 ≤ A := by omega
      nlinarith only [he,hlt,Nat.pow_le_pow_left hlt 2, Nat.mul_le_mul_left A hlt]
  · have hl : s^3 ≤ a^2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
      exact (show s^2*s^3 = s^5 by ring).trans_le hg
    exact (not_le.mpr hsmall) (fifth hs ha he hl)

lemma cubic_bound {p s e d : ℕ} (hs : s.Prime) (hd : 0 < d)
    (hr : F p ∣ F d) (hdiv : d ∣ sigmaPow s e) :
    Nat.gcd (F p) (s^e) * d^3 ≤ 2^6 * (sigmaPow s e)^3 := by
  obtain ⟨a,he⟩ := hdiv
  rw [mul_comm] at he
  have ha := Nat.pos_of_mul_pos_right (he ▸ sigmaPow_pos s e : 0 < a*d)
  let g := Nat.gcd (F p) (s^e)
  have hg : g ∣ s^e := Nat.gcd_dvd_right _ _
  have ht : g ≤ 2^6*a^3 := by
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hs).mp hg
    by_cases h0 : j = 0
    · rw [hj,h0,pow_zero]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsg : s ∣ g := hj ▸ dvd_pow_self _ h0
    have hd' : g ∣ d^2 + 1*d + 1 := by
      rw [one_mul]; exact (Nat.gcd_dvd_left _ _).trans hr
    obtain ⟨⟨v,hv⟩,_,h1,h2⟩ := norms hs.two_le ha le_rfl he hg hsg hd'
    simp only [one_mul] at hv h1 h2
    rw [hj] at hv ⊢
    by_cases h4 : 4 ≤ j
    · exact power_bound hs.two_le ha h4 hv
    by_cases h3 : 2 ≤ j
    · have hsq := h2 (hj ▸ pow_dvd_pow _ h3)
      have hsa : s ≤ 4*a := by
        by_contra! h
        nlinarith [Nat.mul_le_mul_right (s+a) h.le]
      calc s^j ≤ s^3 := Nat.pow_le_pow_right hs.pos (by omega)
        _ ≤ (4*a)^3 := Nat.pow_le_pow_left hsa _
        _ = 2^6*a^3 := by ring
    · rw [show j = 1 by omega, pow_one]
      nlinarith [Nat.pow_le_pow_right ha (by decide : 2 ≤ 3)]
  rw [he]
  exact (Nat.mul_le_mul_right (d^3) ht).trans_eq (by ring)

end PrimeBounds
