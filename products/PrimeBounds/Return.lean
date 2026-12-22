module

public import PrimeBounds.Pair

@[expose] public section

/-! A square in the return path gives a second, shorter congruence. -/

namespace PrimeBounds
variable {a b c u d v N R : ℕ}

lemma return_overlap (ha : a.Prime) (hd0 : 0 < d) (hu0 : 0 < u)
    (hd : F a = b*d) :
    Nat.gcd (a^2) (F b+u) ≤ 17*u*d^2 := by
  let X := 1+d+(u+1)*d^2
  let L := F b+u
  have hx : X ≤ 4*u*d^2 := by
    unfold X
    nlinarith only [Nat.le_mul_of_pos_left (d^2) hu0,hd0,
      Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) d]
  have hx0 : 0 < X := by unfold X; positivity
  have he : d^2*L = a^2*(a^2+2*a+3+d)+a*(2+d)+X := by
    unfold X L F
    unfold F at hd
    zify at hd ⊢
    linear_combination - ((a:ℤ)^2+a+1+b*d+d)*hd
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow ha).mp (Nat.gcd_dvd_left (a^2) L)
  change Nat.gcd (a^2) L ≤ _
  have hh := Nat.gcd_dvd_right (a^2) L
  rw [hj'] at hh ⊢
  have hdiv := dvd_mul_of_dvd_right hh (d^2)
  rw [he] at hdiv
  have hrem := (Nat.dvd_add_right (dvd_mul_of_dvd_left (pow_dvd_pow a hj)
    (a^2+2*a+3+d))).mp (by rw [← add_assoc]; exact hdiv : a^j ∣
      a^2*(a^2+2*a+3+d)+(a*(2+d)+X))
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · rw [pow_zero]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · rw [pow_one] at hrem ⊢
    have hh' := Nat.le_of_dvd hx0 ((Nat.dvd_add_right (dvd_mul_right a (2+d))).mp hrem)
    nlinarith only [hh', hx, Nat.zero_le (u*d^2)]
  have ha2 := Nat.le_of_dvd (by positivity) hrem
  have hs : 6*a*d ≤ a^2+9*d^2 := by nlinarith [sq_nonneg ((a:ℤ)-3*d)]
  nlinarith only [hs,hx,ha2,Nat.le_mul_of_pos_left (d^2) hu0,
    Nat.mul_le_mul_left a (show 2+d ≤ 3*d by omega)]

lemma chain_cost (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : F a = b*d) (hu : F b = c*u) (hv : 0 < v)
    (he : F b*((c+1)*(F a*(b*v))) = 2*(b^2*(c*(a^2*R)))) :
    c ≤ 2^8*a^2*v := by
  have ha0 := ha.pos
  have hb0 := hb.pos
  have hc0 := hc.pos
  have hd0 := Nat.pos_of_mul_pos_left (hd ▸ F_pos a : 0 < b*d)
  have hu0 := Nat.pos_of_mul_pos_left (hu ▸ F_pos b : 0 < c*u)
  have he' : F a*((F b+u)*v) = a^2*(2*b*R) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b*c by positivity)
    rw [hu] at he ⊢
    nlinarith only [he]
  have hc' : ¬ a ∣ F a := by rw [← sigmaPow_two]; exact not_dvd_sigmaPow a 2 ha
  have hx := ((ha.coprime_iff_not_dvd.mpr hc').pow_left 2).dvd_of_dvd_mul_left
    (show a^2 ∣ F a*((F b+u)*v) from ⟨_,he'⟩)
  rw [mul_comm] at hx
  have hbound := (strip (by positivity) hv hx).trans
    (Nat.mul_le_mul_left _ (return_overlap ha hd0 hu0 hd))
  have h1 := hd.ge.trans (F_le_two_mul_sq ha.two_le)
  have h2 := hu.ge.trans (F_le_two_mul_sq hb.two_le)
  have h3 := hbound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 17 ≤ 2^5))))
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul,W_pow,Nat.cast_ofNat]
  weigh [h1,h2,h3]

end PrimeBounds
