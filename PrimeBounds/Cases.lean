module

public import PrimeBounds.Residual

/-! The only nontrivial exponent patterns are (2,1) and (2,2). -/

@[expose] public section

namespace PrimeBounds
open OpnRadical Finset
variable {N w p q R S : ℕ} {T : Finset ℕ} {e : ℕ → ℕ}

/-- Division by the selected prime power in the perfect-number identity. -/
lemma remove_component {i X Y : ℕ} (hp : p.Prime)
    (he : sigmaPow p i * X = 2 * (p^i * Y)) :
    p^i ∣ X ∧ sigmaPow p i ∣ 2*Y ∧ X ≤ 2*Y := by
  have hp0 := hp.pos
  have hc := (hp.coprime_iff_not_dvd.mpr (not_dvd_sigmaPow p i hp)).pow_left i
  rw [← mul_assoc, mul_comm 2, mul_assoc] at he
  refine ⟨hc.dvd_of_dvd_mul_left ⟨_,he⟩, hc.symm.dvd_of_dvd_mul_left ⟨_,he.symm⟩, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p^i by positivity)
  exact (Nat.mul_le_mul_right X (pow_le_sigma p i)).trans_eq he

lemma split_div {r x y : ℕ} (hr : r.Prime) (hd : r^2 ∣ x*y) (hn : ¬ r^2 ∣ x) :
    r ∣ y := by
  by_contra h
  exact hn (((hr.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right hd)

lemma square_case (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hwp : w ≤ p) (hR : 0 < R) (hS : 0 < S) (hb : S ≤ 2*R)
    (hn : N = p^2*(q^2*R)) (hs : F p * (F q * S) = 2*N) :
    11 * W w ≤ 22 * W 2 + 2 * W N := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hfp := F_pos p
  have hfq := F_pos q
  have he' := ge_of_eq hn
  have hd : p^2 ∣ F q * S := (remove_component hp (i := 2) (Y := q^2*R)
    (by rw [sigmaPow_two, ← hn]; exact hs)).1
  have hd' : q^2 ∣ F p * S := (remove_component hq (i := 2) (Y := p^2*R)
    (by rw [sigmaPow_two, mul_left_comm, hs, hn, mul_left_comm (p^2)])).1
  have hqS : q ∣ S := split_div hq hd' (by
    intro h
    have := Nat.le_of_dvd hfp h
    unfold F at this
    nlinarith)
  have hqle := Nat.le_of_dvd hS hqS
  by_cases hp2 : p^2 ∣ F q
  · by_cases hqp : q ∣ F p
    · rw [sq] at hp2
      have hg := reciprocal hq (Nat.mul_pos hp0 hp0) (rel_square p) hqp hp2
      weigh [hwp, hpq.le, he', hqle, hb, hg, F_le_two_mul_sq hq.two_le, hp.one_lt.le]
    · have hq2 := ((hq.coprime_iff_not_dvd.mpr hqp).pow_left 2).dvd_of_dvd_mul_left hd'
      weigh [hwp, hpq.le, he', Nat.le_of_dvd hS hq2, hb, Nat.one_le_iff_ne_zero.mpr hp.ne_zero]
  · have hpS := split_div hp hd hp2
    have hboth := Nat.Prime.dvd_mul_of_dvd_ne hpq.ne hp hq hpS hqS
    weigh [hwp, hpq.le, he', Nat.le_of_dvd hS hboth, hb, Nat.one_le_iff_ne_zero.mpr hp.ne_zero]

lemma mixed_case (ho : Odd N) (hw : 0 < w) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hop : p % 2 = 1) (hoq : q % 2 = 1)
    (hwp : w ≤ p) (hwq : w ≤ q) (hT : ∀ r ∈ T, Nat.Prime r)
    (hodd : ∀ r ∈ T, Odd r)
    (hn : N = p^2*(q*mass T e)) (hs : F p * ((q+1)*sums T e) = 2*N)
    (hb : sums T e ≤ 2 * mass T e) :
    11 * W w ≤ 22 * W 2 + 2 * W N := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hR := mass_pos (e := e) hT
  have hS := sums_pos T e
  have hg0 := Nat.gcd_pos_of_pos_left (mass T e) (F_pos p)
  have hfp := F_pos p
  have hpF : p^2 ≤ F p := by unfold F; omega
  have he := ge_of_eq hn
  have ⟨hd,hout,_⟩ := remove_component (X := (q+1)*sums T e) hp
    (i := 2) (Y := q*mass T e) (by rw [sigmaPow_two, ← hn,hs])
  rw [sigmaPow_two] at hout
  by_cases h : p ∣ q+1
  · have hqf : ¬ q ∣ F p := fun hdq =>
      OPNData.not_dvd_q_add_one_of_dvd_F hp hop hoq hdq h
    have hqS : q ∣ sums T e := by
      have h' := (remove_component hq (i := 1) (Y := p^2*mass T e)
        (X := F p * sums T e) (by rw [sigmaPow_one, pow_one, mul_left_comm, hs, hn,
          mul_left_comm (p^2)])).1
      rw [pow_one] at h'
      exact (hq.dvd_mul.mp h').resolve_left hqf
    have hqle := Nat.le_of_dvd hS hqS
    have hq1 : q + 1 ≤ 2*q := by omega
    by_cases h2 : p^2 ∣ q+1
    · weigh [hwp, hwq, he, hb, hqle, hq1, Nat.le_of_dvd (by omega) h2, hq.one_lt.le]
    have hboth := Nat.Prime.dvd_mul_of_dvd_ne hne hp hq (split_div hp hd h2) hqS
    obtain ⟨k,hk⟩ := h
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p*k)
    have hx := linked_primes hp hq hT hk0 hk hboth
    rw [← mul_assoc, mul_comm 2, mul_assoc] at hout
    have hz := strip hfp (by decide : 0 < 2) ((hq.coprime_iff_not_dvd.mpr hqf).symm.dvd_of_dvd_mul_left hout)
    weigh [hwp, hwq, he, hb, hx, hz, hpF, Nat.le_of_dvd hS hboth, (show p*k ≤ 2*q by omega), hq.one_lt.le]
  · have hd2 := ((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hd
    rw [sq] at hd2
    obtain ⟨m,hm,hgap,hx⟩ := residual hp hq hw ho hop hoq hwp hwq hT hodd hn hs hd2
    rw [← mul_assoc] at hout
    have hz := strip hfp (show 0 < 2*q by positivity) hout
    weigh [hwp, hwq, he, hb, hx, hz, hpF, hgap]

end PrimeBounds
