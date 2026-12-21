module

public import PrimeBounds.Gap

/-! Retain a square of the unused cofactor in the cubic product estimate. -/

@[expose] public section

namespace PrimeBounds
open OpnRadical Finset

variable {N w p q s t i j M U : ℕ} {T : Finset ℕ} {e : ℕ → ℕ}

private lemma rest_odd (ho : Odd N) (hoq : q % 2 = 1)
    (he : F p * ((q+1)*U) = 2*N) : Odd U := by
  have hd : 2 ∣ q+1 := by omega
  obtain ⟨v,hv⟩ := hd
  rw [hv] at he
  have hn : N = F p*v*U := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← he]; ring
  rw [hn] at ho
  exact (Nat.odd_mul.mp ho).2

private lemma unused (hp : p.Prime) (hq : q.Prime) (hw : 0 < w)
    (hwp : w ≤ p) (hwq : w ≤ q) (hM : 0 < M) (hmu : M ≤ U) (hU : Odd U)
    (hs : s.Prime) (ht : t.Prime) (hs' : Odd s) (ht' : Odd t)
    (hsi : s < w → w ≤ sigmaPow s i) (htj : t < w → w ≤ sigmaPow t j)
    (he : F p*((q+1)*(sigmaPow s i*(sigmaPow t j*U))) =
      2*(p^2*(q*(s^i*(t^j*M)))))
    (hc : Nat.gcd (F p) (s^i) * Nat.gcd (F p) (t^j) * p^6 ≤
      2^12 * (sigmaPow s i * sigmaPow t j)^3) :
    ∃ m : ℕ, 0 < m ∧ w ≤ 2^32*m^4 ∧
      Nat.gcd (F p) (s^i*(t^j*M))*p^6*m^2 ≤ 2^12*(sigmaPow s i*(sigmaPow t j*U))^3 := by
  refine ⟨M,hM,gap hp hq hw hwp hwq hM hU hs ht hs' ht' hsi htj he,?_⟩
  have hg : Nat.gcd (F p) (s^i*(t^j*M)) ≤
      Nat.gcd (F p) (s^i)*Nat.gcd (F p) (t^j)*M := by
    rw [← mul_assoc (s^i)]
    exact (gcd_prod_le (F_pos p)).trans
      (Nat.mul_le_mul (gcd_prod_le (F_pos p)) (Nat.le_of_dvd hM (Nat.gcd_dvd_right _ _)))
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg)).trans ?_
  rw [mul_right_comm _ M (p^6), mul_assoc _ M (M^2), show M*M^2 = M^3 by ring]
  exact (Nat.mul_le_mul hc (Nat.pow_le_pow_left hmu 3)).trans_eq (by ring)

/-- Cubic local cost and the gap estimate, using exactly the same set of suppliers. -/
lemma residual (hp : p.Prime) (hq : q.Prime) (hw : 0 < w) (ho : Odd N)
    (hop : p % 2 = 1) (hoq : q % 2 = 1) (hwp : w ≤ p) (hwq : w ≤ q)
    (hT : ∀ r ∈ T, Nat.Prime r) (hodd : ∀ r ∈ T, Odd r)
    (hn : N = p^2*(q*mass T e)) (hs : F p * ((q+1)*sums T e) = 2*N)
    (hd : p*p ∣ sums T e) :
    ∃ m : ℕ, 0 < m ∧ w ≤ 2^32*m^4 ∧
      Nat.gcd (F p) (mass T e)*p^6*m^2 ≤ 2^12*(sums T e)^3 := by
  have he := hs.trans (congrArg (2*·) hn)
  have hu := rest_odd ho hoq hs
  obtain ⟨s,hs',hds⟩ := (prime_dvd_finset_prod_iff hp).mp ((dvd_mul_right p p).trans hd)
  have hts : ∀ r ∈ T.erase s, Nat.Prime r := fun r h => hT r (mem_erase.mp h).2
  have hws := hwp.trans (Nat.le_of_dvd (sigmaPow_pos s (e s)) hds)
  rw [sums_split hs'] at hu
  rw [mass_split hs', sums_split hs'] at he ⊢
  by_cases h2 : p*p ∣ sigmaPow s (e s)
  · have hf : F p ∣ F (p*p) := by
      unfold F; zify
      exact ⟨(p:ℤ)^2-p+1, by ring⟩
    have hx := cubic_bound (hT _ hs') (Nat.mul_pos hp.pos hp.pos) hf h2
    have h0 : sigmaPow p 0 = 1 := by simp [sigmaPow]
    have hc : Nat.gcd (F p) (s^e s) * Nat.gcd (F p) (p^0) * p^6 ≤
        2^12 * (sigmaPow s (e s)*sigmaPow p 0)^3 := by
      simp only [h0,pow_zero,Nat.gcd_one_right,mul_one]
      rw [show (p*p)^3 = p^6 by ring] at hx
      exact hx.trans (Nat.mul_le_mul_right _ (by decide))
    have res := unused hp hq hw hwp hwq (mass_pos (e := e) hts) (mass_le_sums _ _)
      (Nat.odd_mul.mp hu).2 (hT _ hs') hp (hodd _ hs') (Nat.odd_iff.mpr hop)
      (fun _ => hws) (fun h => False.elim (hwp.not_gt h)) (by simp only [h0,pow_zero,one_mul]; exact he) hc
    simpa only [h0,pow_zero,one_mul] using res
  have hrest : p ∣ sums (T.erase s) e := by
    obtain ⟨u,hu'⟩ := id hds
    rw [sums_split hs', hu', mul_assoc] at hd
    have h := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    exact (hp.dvd_mul.mp h).resolve_left fun hpu => h2 (hu' ▸ mul_dvd_mul dvd_rfl hpu)
  obtain ⟨t,ht',hdt⟩ := (prime_dvd_finset_prod_iff hp).mp hrest
  have htt : ∀ r ∈ (T.erase s).erase t, Nat.Prime r := fun r h => hts r (mem_erase.mp h).2
  have hwt := hwp.trans (Nat.le_of_dvd (sigmaPow_pos t (e t)) hdt)
  rw [sums_split ht'] at hu
  rw [mass_split ht', sums_split ht'] at he ⊢
  refine unused hp hq hw hwp hwq (mass_pos htt) (mass_le_sums _ _)
    (Nat.odd_mul.mp (Nat.odd_mul.mp hu).2).2 (hT _ hs') (hts _ ht')
    (hodd _ hs') (hodd _ (mem_of_mem_erase ht')) (fun _ => hws) (fun _ => hwt) he ?_
  have hx := cubic_bound (hT _ hs') hp.pos dvd_rfl hds
  have hy := cubic_bound (hts _ ht') hp.pos dvd_rfl hdt
  rw [show p^6 = p^3*p^3 by ring, mul_mul_mul_comm]
  exact (Nat.mul_le_mul hx hy).trans_eq (by ring)

end PrimeBounds
