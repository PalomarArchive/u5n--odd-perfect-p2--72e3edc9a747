module

public import PrimeBounds.Second
public import PrimeBounds.Largest
public import PrimeBounds.Shift
public import PrimeBounds.Supply

@[expose] public section

/-! Product of two distinct prime factors, with no restriction on their ranks. -/

namespace PrimeBounds
open Finset
variable {N p q : ℕ} {T : Finset ℕ} {e : ℕ → ℕ}

lemma pair_mixed (ho : Odd N) (hp : p.Prime) (hq : q.Prime)
    (hop : p % 2 = 1) (hoq : q % 2 = 1) (hlt : p < q)
    (hT : ∀ r ∈ T, Nat.Prime r) (hodd : ∀ r ∈ T, Odd r)
    (hn : N = p^2*(q*mass T e)) (hs : F p*((q+1)*sums T e) = 2*N)
    (hb : sums T e ≤ 2*mass T e) (hc : q^3 ≤ 8*N) :
    15*(W p + W q) ≤ 60*W 2 + 7*W N := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hR := mass_pos (e:=e) hT
  have hS := sums_pos T e
  have hN : 0 < N := by rw [hn]; positivity
  by_cases hdiv : q ∣ F p
  · have hx := shifted_case hp hq hop hoq hT hn hs hb hdiv
    have hy := (Nat.le_of_dvd (F_pos p) hdiv).trans (F_le_two_mul_sq hp.two_le)
    weigh [hx,hy,(show 1 ≤ N from hN)]
  have hd : q ∣ sums T e := by
    have h' := (remove_component hq (i:=1) (Y:=p^2*mass T e)
      (X:=F p*sums T e) (by rw [sigmaPow_one,pow_one,mul_left_comm,hs,hn,
        mul_left_comm (p^2)])).1
    rw [pow_one] at h'
    exact (hq.dvd_mul.mp h').resolve_left hdiv
  have hx := supply (j:=0) ho hp hq hoq hp hq hp0 le_rfl hlt.le le_rfl hlt.le hT hodd
    (by simpa using hn) (by simpa [show sigmaPow p 0 = 1 by simp [sigmaPow]] using hs) hd
  weigh [hn.ge,hb,hc,hx]

/-- For any ordered pair p < q, the exponent for their product is 7/15. -/
theorem two_product (h : N.Perfect) (ho : Odd N) (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hlt : p < q) : (p*q)^15 ≤ 2^60*N^7 := by
  have hN := h.2
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  have hp0 := pp.pos
  have hq0 := pq.pos
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul,W_pow,Nat.cast_ofNat]
  by_cases he : 2 ≤ N.factorization q
  · weigh [pair_bound h ho hp hq hlt,component_bound h hq he,(show 1 ≤ N from hN)]
  have hq1 : N.factorization q = 1 := by have := exp_pos h hq; omega
  have hc := prime_cube h ho hq
  rcases even_other h ho hp hq hlt.ne hq1 with hp2|hp4
  · obtain ⟨hT,hodd,hm,hs,hb'⟩ := pair_data h ho hp hq hlt.ne
    rw [hp2,hq1,pow_one] at hm
    rw [hp2,hq1,sigmaPow_two,sigmaPow_one] at hs
    exact pair_mixed ho pp pq (odd_factor ho hp) (odd_factor ho hq) hlt hT hodd hm hs hb' hc
  weigh [hc,component_bound h hp hp4,(show 1 ≤ N from hN)]

end PrimeBounds
