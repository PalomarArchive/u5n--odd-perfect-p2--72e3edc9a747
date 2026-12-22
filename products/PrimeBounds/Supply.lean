module

public import PrimeBounds.Residual

@[expose] public section

/-! A single geometric sum supplies one designated prime. -/

namespace PrimeBounds
open Finset
variable {N w p q s t i j M U x : ℕ} {T : Finset ℕ} {e : ℕ → ℕ}

lemma one_gap (hp : p.Prime) (hq : q.Prime) (hw : 0 < w)
    (hwp : w ≤ p) (hwq : w ≤ q) (hM : 0 < M) (hU : Odd U)
    (hs : s.Prime) (ht : t.Prime) (hs' : Odd s) (hwt : w ≤ t)
    (hsi : w ≤ sigmaPow s i)
    (he : F p*((q+1)*(sigmaPow s i*(sigmaPow t j*U))) =
      2*(p^2*(q*(s^i*(t^j*M))))) : w ≤ 2^16*M^2 := by
  have hs0 := hs.pos
  have h0 : min w s ≤ 2^8*M := by
    have a := ordinary hs.two_le (min_le_right w s) i
    have b := ordinary ht.two_le ((min_le_left w s).trans hwt) j
    have hc := stage (c:=1) (d:=1) (f:=1) (g:=1) hp hq (lt_min hw hs0)
      ((min_le_left _ _).trans hwp) ((min_le_left _ _).trans hwq)
      odd_one odd_one hU (by simpa using a) (by simpa using b) he
    simpa using hc
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul,W_pow,Nat.cast_ofNat]
  by_cases hsw : s < w
  · rw [min_eq_right hsw.le] at h0
    have hc := stage (f:=1) (g:=1) hp hq hw hwp hwq hs' odd_one hU (peeled hs.two_le hsi)
      (by simpa using ordinary ht.two_le hwt j) he
    rw [mul_one] at hc
    have h1 : w ≤ 2^8*M*s := hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    weigh [h0,h1]
  rw [min_eq_left (le_of_not_gt hsw)] at h0
  weigh [h0,(show 1 ≤ M from hM)]

lemma supply (ho : Odd N) (hp : p.Prime) (hq : q.Prime) (hoq : q % 2 = 1)
    (ht : t.Prime) (hx : x.Prime) (hw : 0 < w) (hwp : w ≤ p) (hwq : w ≤ q)
    (hwt : w ≤ t) (hwx : w ≤ x) (hT : ∀ r ∈ T, Nat.Prime r) (hodd : ∀ r ∈ T, Odd r)
    (hn : N = p^2*(q*(t^j*mass T e)))
    (he : F p*((q+1)*(sigmaPow t j*sums T e)) = 2*N) (hdiv : x ∣ sums T e) :
    w*x^2 ≤ 2^16*(sums T e)^2 := by
  obtain ⟨s,hs,hd⟩ := (prime_dvd_finset_prod_iff hx).mp hdiv
  have hsi := Nat.le_of_dvd (sigmaPow_pos _ _) hd
  have hT' : ∀ r ∈ T.erase s, Nat.Prime r := fun _ hr => hT _ (mem_of_mem_erase hr)
  have hM := mass_pos (e:=e) hT'
  have hU := sums_pos (T.erase s) e
  have hx0 := hx.pos
  have hS := sigmaPow_pos s (e s)
  rw [sums_split hs,mul_left_comm (sigmaPow t j)] at he
  have hu := (Nat.odd_mul.mp (Nat.odd_mul.mp (rest_odd ho hoq he)).2).2
  rw [hn,mass_split hs,mul_left_comm (t^j)] at he
  have hg := one_gap hp hq hw hwp hwq hM hu (hT _ hs) ht (hodd _ hs) hwt (hwx.trans hsi) he
  rw [sums_split hs]
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul,W_pow,Nat.cast_ofNat]
  weigh [hg,hsi,mass_le_sums (T.erase s) e]

end PrimeBounds
