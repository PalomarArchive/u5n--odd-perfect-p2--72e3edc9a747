module

public import PrimeBounds.Cubic

@[expose] public section

/-! Allocate two prime divisors, with multiplicity, in a product of geometric sums. -/

namespace PrimeBounds
open Finset

def mass (T : Finset ℕ) (e : ℕ → ℕ) := ∏ s ∈ T, s^(e s)
def sums (T : Finset ℕ) (e : ℕ → ℕ) := ∏ s ∈ T, sigmaPow s (e s)

variable {T : Finset ℕ} {e : ℕ → ℕ} {p q s K n C D : ℕ}

lemma mass_split (hs : s ∈ T) :
    mass T e = s^(e s) * mass (T.erase s) e := (mul_prod_erase _ _ hs).symm

lemma sums_split (hs : s ∈ T) :
    sums T e = sigmaPow s (e s) * sums (T.erase s) e := (mul_prod_erase _ _ hs).symm

lemma mass_pos (hT : ∀ s ∈ T, Nat.Prime s) : 0 < mass T e :=
  prod_pos fun s hs => pow_pos (hT s hs).pos _

lemma sums_pos (T : Finset ℕ) (e : ℕ → ℕ) : 0 < sums T e :=
  prod_pos fun s _ => sigmaPow_pos s _

lemma pow_le_sigma (s i : ℕ) : s^i ≤ sigmaPow s i :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self i))

lemma mass_le_sums (T : Finset ℕ) (e : ℕ → ℕ) : mass T e ≤ sums T e :=
  prod_le_prod fun s _ => pow_le_sigma s (e s)

lemma gcd_prod_le {x y z : ℕ} (hx : 0 < x) :
    Nat.gcd x (y*z) ≤ Nat.gcd x y * Nat.gcd x z :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) (Nat.gcd_pos_of_pos_left _ hx))
    (gcd_mul_dvd_mul_gcd x y z)

lemma strip {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : x ∣ y*z) :
    x ≤ y * Nat.gcd x z := by
  rw [mul_comm] at hd
  rw [mul_comm]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) hy)
    (dvd_gcd_mul_of_dvd_mul hd)

def Estimate (L d n C : ℕ) : Prop :=
  ∀ {s i : ℕ}, s.Prime → d ∣ sigmaPow s i →
    Nat.gcd L (s^i) * d^n ≤ C * (sigmaPow s i)^n

private lemma tail_bound (L : ℕ) (hn : 0 < n) (hT : ∀ s ∈ T, Nat.Prime s) :
    Nat.gcd L (mass T e) ≤ (sums T e)^n := by
  exact (Nat.le_of_dvd (mass_pos hT) (Nat.gcd_dvd_right _ _)).trans <|
    (mass_le_sums T e).trans (Nat.le_self_pow hn.ne' _)

private lemma one_bound {L : ℕ} (hL : 0 < L) {r : ℕ} (hr : r.Prime) (hn : 0 < n) (hT : ∀ s ∈ T, Nat.Prime s)
    (rel : Estimate L r n C) (hd : r ∣ sums T e) :
    Nat.gcd L (mass T e) * r^n ≤ C * (sums T e)^n := by
  obtain ⟨s,hs,hd'⟩ := (prime_dvd_finset_prod_iff hr).mp hd
  have ht : ∀ t ∈ T.erase s, Nat.Prime t := fun t h => hT t (mem_erase.mp h).2
  rw [mass_split hs, sums_split hs]
  refine (Nat.mul_le_mul_right _ (gcd_prod_le hL)).trans ?_
  rw [mul_right_comm, mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul (rel (hT _ hs) hd') (tail_bound _ hn ht)

/-- The two primes may coincide. The joint estimate is needed only if a single
component pays for both divisors. -/
lemma allocate {L : ℕ} (hL : 0 < L) (hp : p.Prime) (hq : q.Prime) (hn : 0 < n)
    (hT : ∀ s ∈ T, Nat.Prime s) (first : Estimate L p n C) (second : Estimate L q n D)
    (joint : Estimate L (p*q) n (C*D)) (hd : p*q ∣ sums T e) :
    Nat.gcd L (mass T e) * (p*q)^n ≤ C*D * (sums T e)^n := by
  have hpd : p ∣ sums T e := (dvd_mul_right p q).trans hd
  obtain ⟨s,hs,hd'⟩ := (prime_dvd_finset_prod_iff hp).mp hpd
  have ht : ∀ t ∈ T.erase s, Nat.Prime t := fun t h => hT t (mem_erase.mp h).2
  rw [mass_split hs, sums_split hs]
  refine (Nat.mul_le_mul_right _ (gcd_prod_le hL)).trans ?_
  by_cases hj : p*q ∣ sigmaPow s (e s)
  · rw [mul_right_comm, mul_pow (sigmaPow s _), ← mul_assoc]
    exact Nat.mul_le_mul (joint (hT _ hs) hj) (tail_bound _ hn ht)
  · have hq' : q ∣ sums (T.erase s) e := by
      obtain ⟨u,hu⟩ := hd'
      rw [sums_split hs, hu, mul_assoc] at hd
      have h := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      exact (hq.dvd_mul.mp h).resolve_left fun hqu => hj (hu ▸ mul_dvd_mul dvd_rfl hqu)
    have hx := first (hT _ hs) hd'
    have hy := one_bound hL hq hn ht second hq'
    rw [mul_pow (sigmaPow s _), mul_pow p, mul_mul_mul_comm]
    exact (Nat.mul_le_mul hx hy).trans_eq (by ring)

lemma linked_primes (hp : p.Prime) (hq : q.Prime) (hT : ∀ s ∈ T, Nat.Prime s)
    (hk : 0 < K) (he : q+1 = p*K) (hd : p*q ∣ sums T e) :
    Nat.gcd (F p) (mass T e) * (p*q)^4 ≤ 2^16 * K^4 * (sums T e)^4 := by
  have h : Estimate (F p) p 4 (2^8) := by
    intro s i hs hdi
    simpa using local_bound hs hp.pos (rel_self p) hdi
  have h' : Estimate (F p) q 4 (2^8*K^4) := fun hs => local_bound hs hq.pos (rel_euler hk he)
  rw [show 2^16*K^4 = 2^8*(2^8*K^4) by ring]
  refine allocate (F_pos p) hp hq (by decide : 0 < 4) hT h h' ?_ hd
  intro s i hs hdi
  exact (local_bound hs (Nat.mul_pos hp.pos hq.pos) (rel_joint hk he) hdi).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))

end PrimeBounds
