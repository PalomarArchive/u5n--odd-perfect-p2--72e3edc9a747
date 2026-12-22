module

public import PrimeBounds.Components

@[expose] public section

/-! Auxiliary bounds for one prime power and for a linear Euler factor. -/

namespace PrimeBounds
open Finset
variable {N q s i : ℕ}

/-- A prime power supplying q can share at most twice its quotient with q+1. -/
lemma linear_overlap {a : ℕ} (hs : s.Prime) (hs' : s % 2 = 1)
    (he : sigmaPow s i = q*a) :
    Nat.gcd (q+1) (s^i) ≤ 2*a := by
  have hs2 := hs.two_le
  have ha := Nat.pos_of_mul_pos_left (he ▸ sigmaPow_pos s i : 0 < q*a)
  let g := Nat.gcd (q+1) (s^i)
  have hg : g ∣ s^i := Nat.gcd_dvd_right _ _
  let A := (s-1)*a
  have hA : 1 ≤ A := Nat.mul_pos (by omega) ha
  have he' : A*q+1 = s^(i+1) := by
    have ht := mul_sub_one_sigmaPow s i hs.one_lt.le
    have ht' := Nat.pow_pos hs.pos (n := i+1)
    rw [show A*q = (s-1)*sigmaPow s i by rw [he]; unfold A; ring, ht]
    omega
  have hd : g ∣ A-1 := by
    have h1 : g ∣ A*(q+1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    have h2 : g ∣ A*q+1 := he' ▸ (hg.trans (pow_dvd_pow s (Nat.le_succ i)))
    rw [mul_add,mul_one] at h1
    rw [show A-1=A*q+A-(A*q+1) by omega]
    exact Nat.dvd_sub h1 h2
  obtain ⟨v,hv⟩ := hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hs).mp hg
  have hm : 1 ≡ g [MOD s-1] := by
    rw [hk]
    simpa using ((Nat.modEq_iff_dvd' hs.one_lt.le).mpr (dvd_refl (s-1)) :
      1 ≡ s [MOD s-1]).pow k
  have hv' : s-1 ∣ v+1 := by
    have hx := (hm.mul_right v).add_right 1
    rw [one_mul,show g*v+1=A by omega] at hx
    exact Nat.modEq_zero_iff_dvd.mp (hx.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  have hv2 : s-1 ≤ 2*v := by
    have := Nat.le_of_dvd (Nat.succ_pos v) hv'
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s-1 by omega)
  have h3 : g*v+1 = (s-1)*a := by change g*v+1=A; omega
  change g*(s-1) ≤ 2*a*(s-1)
  nlinarith only [h3, Nat.mul_le_mul_left g hv2]

theorem prime_cube (h : N.Perfect) (ho : Odd N) (hq : q ∈ N.primeFactors) :
    q^3 ≤ 8*N := by
  have pq := Nat.prime_of_mem_primeFactors hq
  have hq0 := pq.pos
  have hN := h.2
  by_cases he : 2 ≤ N.factorization q
  · have hx := component_bound h hq he
    rw [← pow_mul] at hx
    exact (Nat.pow_le_pow_right hq0 (by decide : 3 ≤ 2*2)).trans (hx.trans (by omega))
  have he' : N.factorization q = 1 := by have := exp_pos h hq; omega
  obtain ⟨hn,hd,ho',_⟩ := rest h hq
  rw [he',pow_one] at hn hd
  rw [he',sigmaPow_one] at ho'
  obtain ⟨s,hs,hsd⟩ := (prime_dvd_finset_prod_iff pq).mp hd
  obtain ⟨a,ha⟩ := hsd
  have ps := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hs)
  have hs0 := ps.pos
  have ha0 := Nat.pos_of_mul_pos_left (ha ▸ sigmaPow_pos s (N.factorization s) : 0 < q*a)
  have hM := mass_pos (e := N.factorization) (T := (N.primeFactors.erase q).erase s)
    (fun _ hx => Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hx)))
  rw [mass_split hs] at hn ho'
  rw [mul_comm (s^N.factorization s), ← mul_assoc] at ho'
  have hqg := strip (Nat.succ_pos q) (by positivity) ho'
  have hg := linear_overlap ps (odd_factor ho (mem_of_mem_erase hs)) ha
  have hg0 := Nat.gcd_pos_of_pos_left (s^N.factorization s) (Nat.succ_pos q)
  have hu := sigmaPow_le_two_mul_pow (e:=N.factorization s) ps.two_le
  rw [ha] at hu
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul,W_pow,W_eight,Nat.cast_ofNat]
  weigh [hn.ge,hu,(Nat.le_succ q).trans hqg,hg]

end PrimeBounds
