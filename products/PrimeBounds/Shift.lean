module

public import PrimeBounds.Cases
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! The modulus F(p)+u retains both factors u and q+1 when F(p)=qu. -/

namespace PrimeBounds
open Finset
variable {N p q u : ℕ} {T : Finset ℕ} {e : ℕ → ℕ}

lemma shift_estimate (hp : p.Prime) (hu : 0 < u) (hT : ∀ r ∈ T, Nat.Prime r)
    (hd : p*p ∣ sums T e) :
    Nat.gcd (F p+u) (mass T e) * (p*p)^4 ≤ 2^24 * u^4 * (sums T e)^4 := by
  let K := Nat.sqrt u + 1
  have hK : 0 < K := Nat.succ_pos _
  have hl : u+1 ≤ K^2 := Nat.lt_succ_sqrt' u
  have hh : K^2 ≤ 4*u := by
    unfold K
    nlinarith only [Nat.sqrt_le' u,Nat.sqrt_le_self u,hu]
  have rel : Relation (F p+u) p K := by
    refine ⟨1,u+1,by omega,by omega,by omega,by omega,?_⟩
    exact ⟨1, by unfold F; ring⟩
  have rel2 : Relation (F p+u) (p*p) (K^2) := by
    refine ⟨2*u+1,(u+1)^2,by nlinarith,by nlinarith,by omega,?_,?_⟩
    · nlinarith only [Nat.pow_le_pow_left hl 2,Nat.zero_le ((K^2)^2)]
    · unfold F
      zify
      exact ⟨(p:ℤ)^2 - p + 1 + u,by ring⟩
  have h1 : Estimate (F p+u) p 4 (2^8*K^4) := fun hs => local_bound hs hp.pos rel
  have h2 : Estimate (F p+u) (p*p) 4 (2^8*K^4*(2^8*K^4)) := by
    intro s i hs hdi
    refine (local_bound hs (Nat.mul_pos hp.pos hp.pos) rel2 hdi).trans ?_
    apply Nat.mul_le_mul_right
    rw [show 2^8*K^4*(2^8*K^4) = 2^8*(2^8*(K^2)^4) by ring]
    exact Nat.le_mul_of_pos_left _ (by decide)
  refine (allocate (by positivity) hp hp (by decide : 0 < 4) hT h1 h1 h2 hd).trans ?_
  apply Nat.mul_le_mul_right
  calc
    _ = 2^16*(K^2)^4 := by ring
    _ ≤ 2^16*(4*u)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ = _ := by ring

lemma shifted_case (hp : p.Prime) (hq : q.Prime) (hop : p % 2 = 1) (hoq : q % 2 = 1)
    (hT : ∀ r ∈ T, Nat.Prime r) (hn : N = p^2*(q*mass T e))
    (hs : F p*((q+1)*sums T e) = 2*N) (hb : sums T e ≤ 2*mass T e)
    (hdiv : q ∣ F p) : p^10*q^8 ≤ 2^33*N^4 := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hR := mass_pos (e:=e) hT
  have hS := sums_pos T e
  have hN : 0 < N := by rw [hn]; positivity
  have hd := (remove_component (X:=(q+1)*sums T e) hp (i:=2) (Y:=q*mass T e)
    (by rw [sigmaPow_two,← hn,hs])).1
  have hnot := not_dvd_q_add_one_of_dvd_F hp hop hoq hdiv
  have hd2 := ((hp.coprime_iff_not_dvd.mpr hnot).pow_left 2).dvd_of_dvd_mul_left hd
  obtain ⟨u,hu⟩ := hdiv
  have hu0 := Nat.pos_of_mul_pos_left (hu ▸ F_pos p : 0 < q*u)
  have hout : F p+u ∣ 2*mass T e := by
    obtain ⟨v,hv⟩ := hd2
    refine ⟨v,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2*q by positivity)
    rw [hu,hv,hn] at hs
    rw [hu]
    nlinarith only [hs]
  rw [sq] at hd2
  have hL : 0 < F p+u := by positivity
  have hg := Nat.gcd_pos_of_pos_left (mass T e) hL
  have hg' := strip hL (by decide : 0 < 2) hout
  have h1 : p^2 ≤ F p+u := by unfold F; omega
  have h2 := shift_estimate hp hu0 hT hd2
  have h3 : q*u ≤ 2*p^2 := hu.ge.trans (F_le_two_mul_sq hp.two_le)
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul,W_pow,Nat.cast_ofNat]
  weigh [hn.ge,hb,h1.trans hg',h2,h3]

end PrimeBounds
