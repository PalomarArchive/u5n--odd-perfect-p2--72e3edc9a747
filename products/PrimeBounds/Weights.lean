module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Logarithmic bookkeeping. All constants are rational multiples of `W 2`.
The final inequalities are statements about natural numbers. -/

namespace PrimeBounds

noncomputable def W (n : ℕ) := Real.log n

lemma W_nonneg (n : ℕ) : 0 ≤ W n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [W]
  exact Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)

lemma W_mono {a b : ℕ} (h : a ≤ b) : W a ≤ W b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [W] using W_nonneg b
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma le_of_W_le {a b : ℕ} (hb : 0 < b) (h : W a ≤ W b) : a ≤ b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  exact_mod_cast (Real.log_le_log_iff (by positivity : (0:ℝ) < a)
    (by positivity : (0:ℝ) < b)).mp h

lemma W_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : W (a * b) = W a + W b := by
  simp only [W, Nat.cast_mul, Real.log_mul (by positivity : (a : ℝ) ≠ 0)
    (by positivity : (b : ℝ) ≠ 0)]

lemma W_pow (a k : ℕ) : W (a ^ k) = k * W a := by simp [W, Real.log_pow]

lemma W_one : W 1 = 0 := by simp [W]
lemma W_four : W 4 = 2 * W 2 := by simpa using W_pow 2 2
lemma W_eight : W 8 = 3 * W 2 := by simpa using W_pow 2 3
lemma W_sixteen : W 16 = 4 * W 2 := by simpa using W_pow 2 4
lemma W_thirtytwo : W 32 = 5 * W 2 := by simpa using W_pow 2 5

/-- Expand a list of multiplicative bounds and check their linear consequence. -/
macro "weigh " "[" hs:term,* "]" : tactic => do
  let mut facts ← `(W_nonneg 2)
  for h in hs.getElems do
    facts ← `(And.intro (W_mono $h) $facts)
  `(tactic| (
    have hw := $facts
    simp (disch := positivity) only [W_mul, W_pow, W_one, W_four, W_eight, W_sixteen,
      W_thirtytwo, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hw
    linarith only [hw]))

end PrimeBounds
