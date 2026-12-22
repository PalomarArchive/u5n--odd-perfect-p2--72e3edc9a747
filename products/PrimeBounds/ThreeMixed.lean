module

public import PrimeBounds.Return

@[expose] public section

/-! The two square components and a linear Euler component. -/

namespace PrimeBounds
open Finset
variable {N a b c S : ℕ} {T : Finset ℕ} {e : ℕ → ℕ}

/-- If c is paid for by a square component, b must occur in the remaining sums. -/
lemma forced_supplier (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hob : b % 2 = 1) (hoc : c % 2 = 1) (hab : a < b) (hbc : b < c)
    (hbd : b^2 ∣ (c+1)*(F a*S)) (hcd : c ∣ F b*(F a*S)) (hne : ¬ c ∣ S) :
    c ≤ 2*b^2 ∧ b ∣ S := by
  have hfa : F a+1 < b^2 := by
    unfold F
    nlinarith [ha.two_le]
  rcases hc.dvd_mul.mp hcd with hd|hd
  · have hnot := not_dvd_q_add_one_of_dvd_F hb hob hoc hd
    have hba := ((hb.coprime_iff_not_dvd.mpr hnot).pow_left 2).dvd_of_dvd_mul_left hbd
    exact ⟨(Nat.le_of_dvd (F_pos b) hd).trans (F_le_two_mul_sq hb.two_le),
      split_div hb hba (fun h => by have := Nat.le_of_dvd (F_pos a) h; omega)⟩
  have hca := (hc.dvd_mul.mp hd).resolve_right hne
  have hcl := Nat.le_of_dvd (F_pos a) hca
  have hnot : ¬ b ∣ F a := by
    intro h
    have hh := Nat.le_of_dvd (F_pos a) (Nat.Prime.dvd_mul_of_dvd_ne hbc.ne hb hc h hca)
    nlinarith only [hh,hfa,Nat.mul_le_mul_left b hbc.le]
  rw [mul_left_comm] at hbd
  have hbs := ((hb.coprime_iff_not_dvd.mpr hnot).pow_left 2).dvd_of_dvd_mul_left hbd
  exact ⟨by omega,split_div hb hbs (fun h => by have := Nat.le_of_dvd (Nat.succ_pos c) h; omega)⟩

lemma triple_mixed (ho : Odd N) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hob : b % 2 = 1) (hoc : c % 2 = 1) (hab : a < b) (hbc : b < c)
    (hT : ∀ r ∈ T, Nat.Prime r) (hodd : ∀ r ∈ T, Odd r)
    (hn : N = b^2*(c*(a^2*mass T e)))
    (he : F b*((c+1)*(F a*sums T e)) = 2*N)
    (hS : sums T e ≤ 2*mass T e) :
    35*(W a+W b+W c) ≤ 185*W 2 + 19*W N := by
  have ha0 := ha.pos
  have hb0 := hb.pos
  have hc0 := hc.pos
  have hR := mass_pos (e:=e) hT
  have hS0 := sums_pos T e
  have hN : 0 < N := by rw [hn]; positivity
  by_cases hcs : c ∣ sums T e
  · weigh [hn.ge,hS,Nat.le_of_dvd hS0 hcs,(show 1 ≤ N from hN)]
  have hbd := (remove_component hb (i:=2) (Y:=c*(a^2*mass T e))
    (X:=(c+1)*(F a*sums T e)) (by rw [sigmaPow_two,he,hn])).1
  have hcd := (remove_component hc (i:=1) (Y:=b^2*(a^2*mass T e))
    (X:=F b*(F a*sums T e)) (by rw [sigmaPow_one,pow_one,mul_left_comm,he,hn,
      mul_left_comm (b^2)])).1
  rw [pow_one] at hcd
  obtain ⟨hcl,hbs⟩ := forced_supplier ha hb hc hob hoc hab hbc hbd hcd hcs
  have hx := supply ho hb hc hoc ha hb ha0 hab.le (hab.trans hbc).le le_rfl hab.le hT hodd hn
    (by rw [sigmaPow_two]; exact he) hbs
  by_cases hcb : c ∣ F b
  · by_cases hba : b ∣ F a
    · obtain ⟨d,hd⟩ := hba
      obtain ⟨u,hu⟩ := hcb
      obtain ⟨v,hv⟩ := hbs
      have hv0 := Nat.pos_of_mul_pos_left (hv ▸ hS0 : 0 < b*v)
      have hcost := chain_cost (R:=mass T e) ha hb hc hd hu hv0
        (by rw [← hv,he,hn])
      rw [hv] at hx hS
      weigh [hn.ge,hS,hcl,hx,hcost]
    have h1 := not_dvd_q_add_one_of_dvd_F hb hob hoc hcb
    have h2 := ((hb.coprime_iff_not_dvd.mpr h1).pow_left 2).dvd_of_dvd_mul_left hbd
    have h3 := ((hb.coprime_iff_not_dvd.mpr hba).pow_left 2).dvd_of_dvd_mul_left h2
    weigh [hn.ge,hS,hcl,Nat.le_of_dvd hS0 h3,(show 1 ≤ N from hN)]
  have hca := (hc.dvd_mul.mp ((hc.dvd_mul.mp hcd).resolve_left hcb)).resolve_right hcs
  have hcl' := (Nat.le_of_dvd (F_pos a) hca).trans (F_le_two_mul_sq ha.two_le)
  weigh [hn.ge,hS,hcl',hx,hab.le,(show 1 ≤ N from hN)]

end PrimeBounds
