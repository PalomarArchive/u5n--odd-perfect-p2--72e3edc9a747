module

public import OpnRadical.Weights
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace OpnRadical

open Finset ArithmeticFunction

/-- The cyclotomic polynomial value `F(x) = x^2 + x + 1 = σ(x^2)`. -/
def F (x : ℕ) : ℕ := x ^ 2 + x + 1

/-- Sum of divisors of a prime power `p^e`, i.e., `∑_{i=0}^e p^i`. -/
def sigmaPow (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

lemma F_pos (x : ℕ) : 0 < F x := by unfold F; positivity

lemma F_odd (x : ℕ) : F x % 2 = 1 := by
  unfold F
  have hx2 : x ^ 2 % 2 = x % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  omega

lemma F_le_two_mul_sq {x : ℕ} (hx : 2 ≤ x) : F x ≤ 2 * x ^ 2 := by
  unfold F; nlinarith

lemma sigmaPow_two (p : ℕ) : sigmaPow p 2 = F p := by
  simp [sigmaPow, F, sum_range_succ]
  ring

lemma sigmaPow_one (p : ℕ) : sigmaPow p 1 = p + 1 := by
  simp [sigmaPow, sum_range_succ]
  ring

lemma sigmaPow_four (p : ℕ) : sigmaPow p 4 = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  simp [sigmaPow, sum_range_succ]
  ring

lemma sigmaPow_pos (p e : ℕ) : 0 < sigmaPow p e := by
  unfold sigmaPow
  calc 0 < p ^ 0 := by simp
    _ ≤ ∑ i ∈ range (e + 1), p ^ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos e))

lemma mul_sub_one_sigmaPow (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * sigmaPow p e = p ^ (e + 1) - 1 := by
  induction e with
  | zero => simp [sigmaPow]
  | succ k ih =>
    rw [sigmaPow, sum_range_succ, mul_add, ← sigmaPow, ih]
    have h1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    zify [hp, h1, h2]
    ring

lemma sigmaPow_le_two_mul_pow {p e : ℕ} (hp : 2 ≤ p) : sigmaPow p e ≤ 2 * p ^ e := by
  have h := mul_sub_one_sigmaPow p e (by omega)
  have h1 : (p - 1) * sigmaPow p e < p ^ (e + 1) := by
    rw [h]
    exact Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)
  have h2 : p ^ (e + 1) ≤ (p - 1) * (2 * p ^ e) := by
    rw [pow_succ']
    have : p ≤ 2 * (p - 1) := by omega
    calc p * p ^ e ≤ (2 * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ this
      _ = (p - 1) * (2 * p ^ e) := by ring
  exact Nat.le_of_mul_le_mul_left (le_trans (le_of_lt h1) h2) (by omega)

lemma sigmaPow_eq_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    sigmaPow p e = ArithmeticFunction.sigma 1 (p ^ e) := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp [sigmaPow]

lemma sigmaPow_mod_prime (p e : ℕ) (hp : p.Prime) : sigmaPow p e % p = 1 := by
  induction e with
  | zero => simp [sigmaPow, Nat.mod_eq_of_lt hp.one_lt]
  | succ k ih =>
    rw [sigmaPow, sum_range_succ, ← sigmaPow, Nat.add_mod, ih]
    have hd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    rw [Nat.mod_eq_zero_of_dvd hd, add_zero]
    exact Nat.mod_eq_of_lt hp.one_lt

lemma not_dvd_sigmaPow (p e : ℕ) (hp : p.Prime) : ¬ p ∣ sigmaPow p e := by
  intro h
  have h1 := sigmaPow_mod_prime p e hp
  rw [Nat.mod_eq_zero_of_dvd h] at h1
  omega

lemma sigmaPow_mod_two {p e : ℕ} (hp : p % 2 = 1) : sigmaPow p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp [sigmaPow]
  | succ k ih =>
    rw [sigmaPow, sum_range_succ, ← sigmaPow, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

lemma sigmaPow_odd_mul_factor (p j : ℕ) :
    sigmaPow p (2 * j + 1) = (p + 1) * ∑ i ∈ range (j + 1), (p ^ 2) ^ i := by
  induction j with
  | zero => simp [sigmaPow, sum_range_succ]; ring
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [h2]
    unfold sigmaPow
    rw [sum_range_succ, sum_range_succ]
    change sigmaPow p (2 * k + 1) + p ^ (2 * k + 2) + p ^ (2 * k + 3) =
      (p + 1) * ∑ i ∈ range ((k + 1) + 1), (p ^ 2) ^ i
    rw [ih]
    conv_rhs => rw [sum_range_succ, mul_add]
    have hp1 : (p ^ 2) ^ (k + 1) = p ^ (2 * k + 2) := by rw [← pow_mul, mul_add]
    have hp2 : p * p ^ (2 * k + 2) = p ^ (2 * k + 3) := by rw [← pow_succ']
    rw [hp1]
    ring

lemma odd_sq_sum_mod_two {p j : ℕ} (hp : p % 2 = 1) :
    (∑ i ∈ range (j + 1), (p ^ 2) ^ i) % 2 = (j + 1) % 2 := by
  have hp2 : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hp]
  induction j with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp2, one_pow]
    omega

lemma prime_dvd_finset_prod_iff {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

lemma factorization_prod_apply {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (mem_insert_of_mem hi))
    rw [Nat.factorization_mul ha0 hs0, add_apply,
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

/-- Product of `sigmaPow p (n.factorization p)` over `n.primeFactors` equals `σ_1(n)`. -/
lemma prod_sigmaPow_eq_sigma {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, sigmaPow p (n.factorization p) = ArithmeticFunction.sigma 1 n := by
  have hmul : ArithmeticFunction.IsMultiplicative (ArithmeticFunction.sigma 1) :=
    ArithmeticFunction.isMultiplicative_sigma
  have hfac := Nat.prod_factorization_pow_eq_self hn
  conv_rhs => rw [← hfac]
  rw [Finsupp.prod, Nat.support_factorization]
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∏ p ∈ s, sigmaPow p (n.factorization p) =
        ArithmeticFunction.sigma 1 (∏ p ∈ s, p ^ n.factorization p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [hmul.1]
    | insert a s ha ih =>
      intro hpr
      have ha_pr : a.Prime := hpr a (mem_insert_self a s)
      have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hpr p (mem_insert_of_mem hp)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ s, p ^ n.factorization p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes ha_pr (hs_pr p hp)).mpr (fun h => ha (h ▸ hp)))
      rw [hmul.map_mul_of_coprime hcop, ← sigmaPow_eq_sigma_prime_pow ha_pr, ih hs_pr]
  exact hgen n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

/-- Euler's structure theorem for odd perfect numbers. -/
theorem euler_odd_perfect {N : ℕ} (hN : N.Perfect) (hodd : Odd N) :
    ∃ q ∈ N.primeFactors,
      q % 4 = 1 ∧
      N.factorization q % 4 = 1 ∧
      (∀ p ∈ N.primeFactors.erase q, Even (N.factorization p) ∧ 2 ≤ N.factorization p) := by
  have hNpos : 0 < N := hN.2
  have hN0 : N ≠ 0 := Nat.ne_of_gt hNpos
  have hsig : ArithmeticFunction.sigma 1 N = 2 * N := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hNpos).mp hN
  have hprod : ∏ p ∈ N.primeFactors, sigmaPow p (N.factorization p) = 2 * N := by
    rw [prod_sigmaPow_eq_sigma hN0, hsig]
  have h2_not_dvd_N : ¬ 2 ∣ N := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hodd
  have h2val : (2 * N).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by omega) hN0, add_apply]
    rw [Nat.Prime.factorization_self Nat.prime_two]
    rw [Nat.factorization_eq_zero_of_not_dvd h2_not_dvd_N]
  have hsum_val : ∑ p ∈ N.primeFactors, (sigmaPow p (N.factorization p)).factorization 2 = 1 := by
    have h1 : (∏ p ∈ N.primeFactors, sigmaPow p (N.factorization p)).factorization 2 = 1 := by
      rw [hprod, h2val]
    rw [factorization_prod_apply (fun p _ => Nat.ne_of_gt (sigmaPow_pos p _))] at h1
    exact h1
  have hex : ∃ q ∈ N.primeFactors, (sigmaPow q (N.factorization q)).factorization 2 = 1 ∧
      ∀ p ∈ N.primeFactors.erase q, (sigmaPow p (N.factorization p)).factorization 2 = 0 := by
    by_contra hne
    push Not at hne
    have hpos_ex : ∃ q ∈ N.primeFactors, 0 < (sigmaPow q (N.factorization q)).factorization 2 := by
      by_contra hall
      push Not at hall
      have : ∑ p ∈ N.primeFactors, (sigmaPow p (N.factorization p)).factorization 2 = 0 :=
        Finset.sum_eq_zero (fun p hp => Nat.eq_zero_of_le_zero (hall p hp))
      omega
    obtain ⟨q, hq, hqpos⟩ := hpos_ex
    have hqle : (sigmaPow q (N.factorization q)).factorization 2 ≤ 1 := by
      rw [← hsum_val]
      exact Finset.single_le_sum
        (f := fun p => (sigmaPow p (N.factorization p)).factorization 2)
        (fun _ _ => Nat.zero_le _) hq
    have hq1 : (sigmaPow q (N.factorization q)).factorization 2 = 1 := by omega
    have hrest_zero : ∑ p ∈ N.primeFactors.erase q, (sigmaPow p (N.factorization p)).factorization 2 = 0 := by
      have hsp := Finset.add_sum_erase N.primeFactors
        (fun p => (sigmaPow p (N.factorization p)).factorization 2) hq
      omega
    obtain ⟨p, hp, hpne⟩ := hne q hq hq1
    have hp_le := Finset.single_le_sum
      (f := fun p => (sigmaPow p (N.factorization p)).factorization 2)
      (fun _ _ => Nat.zero_le _) hp
    omega
  obtain ⟨q, hq, hq_v2, hrest_v2⟩ := hex
  have hodd_of_mem : ∀ p ∈ N.primeFactors, p % 2 = 1 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h => h2_not_dvd_N (h ▸ hp_dvd)
    exact Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp_ne2)
  have hq_odd := hodd_of_mem q hq
  have h2_dvd_sq : 2 ∣ sigmaPow q (N.factorization q) := by
    have : 1 ≤ (sigmaPow q (N.factorization q)).factorization 2 := by omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      (Nat.ne_of_gt (sigmaPow_pos _ _))).mpr this |> fun h => by simpa using h
  have h4_ndvd_sq : ¬ 4 ∣ sigmaPow q (N.factorization q) := by
    intro h4
    have h4' : 2 ^ 2 ∣ sigmaPow q (N.factorization q) := by simpa using h4
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      (Nat.ne_of_gt (sigmaPow_pos _ _))).mp h4'
    omega
  have heq_odd : N.factorization q % 2 = 1 := by
    have hm := sigmaPow_mod_two hq_odd (e := N.factorization q)
    have hz : sigmaPow q (N.factorization q) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd_sq
    omega
  obtain ⟨j, hj⟩ : ∃ j, N.factorization q = 2 * j + 1 := ⟨N.factorization q / 2, by omega⟩
  have hfac_q := sigmaPow_odd_mul_factor q j
  rw [← hj] at hfac_q
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · have h4_ndvd_q1 : ¬ 4 ∣ (q + 1) := fun h4 => h4_ndvd_sq (hfac_q ▸ dvd_mul_of_dvd_left h4 _)
    omega
  · have h2_q1 : 2 ∣ (q + 1) := Nat.dvd_of_mod_eq_zero (by omega)
    have hodd_sum : (∑ i ∈ range (j + 1), (q ^ 2) ^ i) % 2 = 1 := by
      by_contra h
      have h2s : 2 ∣ ∑ i ∈ range (j + 1), (q ^ 2) ^ i := Nat.dvd_of_mod_eq_zero (by omega)
      have h4 : 4 ∣ sigmaPow q (N.factorization q) := by
        rw [hfac_q]
        have := mul_dvd_mul h2_q1 h2s
        simpa using this
      exact h4_ndvd_sq h4
    have hj_mod := odd_sq_sum_mod_two hq_odd (j := j)
    omega
  · intro p hp
    have hp_mem : p ∈ N.primeFactors := Finset.mem_of_mem_erase hp
    have hp_odd := hodd_of_mem p hp_mem
    have hv0 := hrest_v2 p hp
    have h2ndvd : ¬ 2 ∣ sigmaPow p (N.factorization p) := by
      intro hd
      have h1 : 1 ≤ (sigmaPow p (N.factorization p)).factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two (Nat.ne_of_gt (sigmaPow_pos _ _)) hd
      omega
    have hmod := sigmaPow_mod_two hp_odd (e := N.factorization p)
    have hmod1 : sigmaPow p (N.factorization p) % 2 = 1 := by omega
    have heven : Even (N.factorization p) := Nat.even_iff.mpr (by omega)
    have hpos : 1 ≤ N.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_mem) hN0
        (Nat.dvd_of_mem_primeFactors hp_mem)
    exact ⟨heven, by obtain ⟨k, hk⟩ := heven; omega⟩

namespace OPNData

/-- A prime `p` supplying `q` via `q ∣ F(p)` cannot divide `q + 1`. -/
lemma not_dvd_q_add_one_of_dvd_F {p q : ℕ} (hp : p.Prime)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hd : q ∣ F p) : ¬ p ∣ (q + 1) := by
  intro hpq1
  obtain ⟨u, hu⟩ := hd
  have hu_odd : u % 2 = 1 := by
    have hF_odd := F_odd p
    rw [hu, Nat.mul_mod, hq_odd] at hF_odd
    omega
  have hpu1 : p ∣ (u + 1) := by
    have h1 : F p + u = u * (q + 1) := by rw [hu]; ring
    have h2 : F p + u = p * (p + 1) + (u + 1) := by unfold F; ring
    have hd1 : p ∣ u * (q + 1) := dvd_mul_of_dvd_right hpq1 u
    rw [← h1, h2] at hd1
    exact (Nat.dvd_add_right (dvd_mul_right p (p + 1))).mp hd1
  have hq_ge : 2 * p ≤ q + 1 := by
    obtain ⟨a, ha⟩ := hpq1
    have ha_even : a % 2 = 0 := by
      have : (q + 1) % 2 = 0 := by omega
      rw [ha, Nat.mul_mod, hp_odd] at this; omega
    have ha_pos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp at ha
      · exact h
    have : 2 ≤ a := by omega
    nlinarith
  have hu_ge : 2 * p ≤ u + 1 := by
    obtain ⟨b, hb⟩ := hpu1
    have hb_even : b % 2 = 0 := by
      have : (u + 1) % 2 = 0 := by omega
      rw [hb, Nat.mul_mod, hp_odd] at this; omega
    have hb_pos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · simp at hb
      · exact h
    have : 2 ≤ b := by omega
    nlinarith
  have hp2 : 3 ≤ p := by have := hp.two_le; omega
  have hprod : (2 * p - 1) * (2 * p - 1) ≤ q * u :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [← hu] at hprod
  unfold F at hprod
  zify [show 1 ≤ 2 * p by omega] at hprod
  nlinarith

end OPNData

end OpnRadical
