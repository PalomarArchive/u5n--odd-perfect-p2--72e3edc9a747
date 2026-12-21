module

public import OpnRadical.Core
public import Mathlib.Tactic.LinearCombination

/-! Local intersection of a geometric sum's input with a fixed cyclotomic value. -/

@[expose] public section

namespace PrimeBounds
open OpnRadical

/-- A quadratic relation for the part d removed from a geometric sum. -/
def Relation (p d K : ℕ) : Prop :=
  ∃ b B : ℕ, 1 ≤ B ∧ b ≤ B ∧ b ≤ 3*K ∧ B ≤ 3 * K ^ 2 ∧ F p ∣ d ^ 2 + b * d + B

lemma rel_self (p : ℕ) : Relation p p 1 :=
  ⟨1, 1, le_rfl, le_rfl, by decide, by decide, by simp [F]⟩

lemma rel_square (p : ℕ) : Relation p (p*p) 1 := by
  refine ⟨1, 1, le_rfl, le_rfl, by decide, by decide, ?_⟩
  unfold F
  zify
  exact ⟨(p:ℤ)^2 - p + 1, by ring⟩

lemma rel_euler {p q k : ℕ} (hk : 0 < k) (he : q + 1 = p*k) : Relation p q k := by
  refine ⟨k+2, k^2+k+1, by omega, by nlinarith, by omega, by nlinarith, ?_⟩
  refine ⟨k^2, ?_⟩
  unfold F
  zify at he ⊢
  linear_combination (q + 1 + p*k + k : ℤ) * he

lemma rel_joint {p q k : ℕ} (hk : 0 < k) (he : q + 1 = p*k) : Relation p (p*q) k := by
  refine ⟨k-1, k^2+k+1, by omega, by omega, by omega, by nlinarith, ?_⟩
  unfold F
  zify [hk] at he ⊢
  refine ⟨(q:ℤ)^2 - k*q + (k:ℤ)^2, ?_⟩
  linear_combination (-p*q - q + p*k + k + 1 : ℤ) * he

lemma norms {s e a d g b B : ℕ}
    (hs : 2 ≤ s) (ha : 0 < a) (hb : b ≤ B)
    (he : sigmaPow s e = a*d) (hg : g ∣ s^e) (hsg : s ∣ g)
    (hr : g ∣ d^2 + b*d + B) :
    (∃ v, g*v + b*((s-1)*a) = 1 + B*((s-1)*a)^2) ∧
    g ≤ 1 + B*(a*s)^2 ∧ s ≤ 1 + B*a^2 + b*a ∧
    (s^2 ∣ g → s^2 ≤ (1 + B*a^2 + b*a) + s*(b*a+2)) := by
  let A := (s-1)*a
  have hA : 1 ≤ A := Nat.mul_pos (by omega) ha
  have hA' : A ≤ s*a := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h1 : g ∣ A*d + 1 := by
    have ht := mul_sub_one_sigmaPow s e (by omega)
    rw [he, ← mul_assoc] at ht
    change A*d = _ at ht
    rw [ht, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), pow_succ]
    exact dvd_mul_of_dvd_left hg s
  have hle : b*A ≤ B*A^2 :=
    Nat.mul_le_mul hb (by nlinarith)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hle
  have hgu : g ∣ 1+u := by
    zify at h1 hr hu ⊢
    have hi : 1 + (u:ℤ) =
        (A:ℤ)^2*(d^2 + b*d + B) - (A*d+1)*(A*d-1+b*A) := by
      linear_combination -hu
    rw [hi]
    exact dvd_sub (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_left h1 _)
  obtain ⟨v,hv⟩ := id hgu
  refine ⟨⟨v, ?_⟩, ?_, ?_⟩
  · change g*v+b*A = 1+B*A^2
    omega
  · have hx := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hA' 2)
    rw [mul_comm s a] at hx
    have := Nat.le_of_dvd (Nat.succ_pos u) (show g ∣ u+1 by rwa [add_comm])
    omega
  · have hd : s ∣ 1+u := hsg.trans hgu
    have hsa : A + a = s*a := by
      unfold A
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hu0 : s ∣ 1 + B*a^2 + b*a := by
      zify at hd hu hsa ⊢
      have hi : 1 + (B:ℤ)*a^2 + b*a = 1 + u + s*(a*(b+B*(a-A))) := by
        linear_combination hu + (b + B*(a-A) : ℤ)*hsa
      rw [hi]
      exact dvd_add hd (dvd_mul_right _ _)
    refine ⟨Nat.le_of_dvd (by omega) hu0, ?_⟩
    intro h2
    apply Nat.le_of_dvd (by omega)
    have hshift : (1+u) + s*((1+B*a^2+b*a)*2) =
        (1+B*a^2+b*a) + s*(b*a+2) + s^2*(B*a^2) := by
      zify at hu hsa ⊢
      linear_combination -hu + (B*A + B*(s*a-a) - b : ℤ)*hsa
    have hsum := dvd_add (h2.trans hgu)
      (show s^2 ∣ s*((1+B*a^2+b*a)*2) by
        rw [sq]; exact mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_left hu0 _))
    rw [hshift] at hsum
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hsum

/-- No restriction on the exponent e. Only a divisor of the sum is specified. -/
lemma local_bound {p s e d K : ℕ} (hs : s.Prime) (hd : 0 < d)
    (hrel : Relation p d K) (hdiv : d ∣ sigmaPow s e) :
    Nat.gcd (F p) (s^e) * d^4 ≤ 2^8 * K^4 * (sigmaPow s e)^4 := by
  obtain ⟨b,B,hB,hb,hbK,hK,hr⟩ := hrel
  have hk : 0 < K := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hK; omega
  obtain ⟨a,he⟩ := hdiv
  rw [mul_comm] at he
  have ha : 0 < a := Nat.pos_of_mul_pos_right (he ▸ sigmaPow_pos s e : 0 < a*d)
  let g := Nat.gcd (F p) (s^e)
  have hg : g ∣ s^e := Nat.gcd_dvd_right _ _
  have ht : g ≤ 2^8*(a*K)^4 := by
    by_cases h : g = 1
    · rw [h]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsg : s ∣ g := by
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hs).mp hg
      rw [hj]
      exact dvd_pow_self _ (by intro hj0; simp [hj0] at hj; contradiction)
    obtain ⟨_,hL,hS,hS2⟩ := norms hs.two_le ha hb he hg hsg ((Nat.gcd_dvd_left _ _).trans hr)
    have hs0 := hs.pos
    have hu : 1 + B*a^2 + b*a ≤ 7*(a*K)^2 := by
      have h1 : 1 ≤ (a*K)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h2 := Nat.mul_le_mul_right (a^2) hK
      have h3 := Nat.mul_le_mul (hb.trans hK) (show a ≤ a^2 by nlinarith)
      nlinarith only [h1,h2,h3]
    by_cases hg2 : s^2 ∣ g
    · have hS' : s ≤ 7*(a*K) := by
        have ht : b*a + 2 ≤ 5*(a*K) := by
          nlinarith only [Nat.mul_le_mul_right a hbK, (show 1 ≤ a*K from Nat.mul_pos ha hk)]
        by_contra! hlt
        nlinarith only [hS2 hg2, hu, Nat.mul_le_mul_left s ht,
          Nat.mul_le_mul_right (s+2*(a*K)) hlt, (show 0 < (a*K)^2 by positivity)]
      have hL' : g ≤ 4*(a*K)^2*s^2 := by
        have h1 : 1 ≤ (a*K)^2*s^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith only [hL,h1,Nat.mul_le_mul_right ((a*s)^2) hK]
      calc g ≤ 4*(a*K)^2*s^2 := hL'
        _ ≤ 4*(a*K)^2*(7*(a*K))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS' _)
        _ ≤ 2^8*(a*K)^4 := by nlinarith only [Nat.zero_le ((a*K)^4)]
    · obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hs).mp hg
      have hj1 : j ≤ 1 := by
        by_contra! h2
        exact hg2 (hj ▸ pow_dvd_pow _ h2)
      have hgs : g ≤ s := by rw [hj]; simpa using Nat.pow_le_pow_right hs0 hj1
      have hx := Nat.pow_le_pow_right (Nat.mul_pos ha hk) (show 2 ≤ 4 by decide)
      exact (hgs.trans (hS.trans hu)).trans (Nat.mul_le_mul (by decide) hx)
  rw [he]
  exact (Nat.mul_le_mul_right (d^4) ht).trans_eq (by ring)

/-- Only the first congruence modulo r is needed for a reciprocal edge. -/
lemma reciprocal {p r d k : ℕ} (hr : r.Prime) (hd : 0 < d) (hrel : Relation p d k)
    (h : r ∣ F p) (hdv : d ∣ F r) : r*d^2 ≤ 2^3*k^2*(F r)^2 := by
  obtain ⟨b,B,hB,hb,_,hk,hrel⟩ := hrel
  obtain ⟨a,he⟩ := hdv
  rw [mul_comm] at he
  have ha : 0 < a := Nat.pos_of_mul_pos_right (he ▸ F_pos r : 0 < a*d)
  have hk0 : 0 < k := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hk; omega
  have hs := (norms hr.two_le ha hb (show sigmaPow r 2 = a*d by rw [sigmaPow_two, he])
    (dvd_pow_self r (by decide : 2 ≠ 0)) dvd_rfl (h.trans hrel)).2.2.1
  have hx : r ≤ 2^3*(a*k)^2 := by
    have h1 : 1 ≤ (a*k)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2 := Nat.mul_le_mul_right (a^2) hk
    have h3 := Nat.mul_le_mul (hb.trans hk) (show a ≤ a^2 by nlinarith)
    nlinarith only [hs,h1,h2,h3]
  rw [he]
  exact (Nat.mul_le_mul_right (d^2) hx).trans_eq (by ring)

end PrimeBounds
