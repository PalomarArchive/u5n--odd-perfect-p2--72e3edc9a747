module

public import PrimeBounds.Product

/-! A two-step abundancy estimate with loose constants. The prime-factor removal
idea is due to B. A. Taylor, preprint, Zenodo 24944828, §2.
Odd numerators let us use the same integer separation at all three stages. -/

@[expose] public section

namespace PrimeBounds
open OpnRadical

private structure Near (z m x y : ℕ) : Prop where
  pos : 0 < x
  pos' : 0 < y
  up : x*z ≤ y*(z+m)
  down : y*z ≤ x*(z+m)

variable {z m n x y X Y p q w s t i j M U : ℕ}

private lemma cross (hz : 0 < z)
    (h : x*z ≤ y*(z+m)) (g : X*z ≤ Y*(z+n)) :
    x*X*z ≤ y*Y*(z+(m+n+m*n)) := by
  apply Nat.le_of_mul_le_mul_right _ hz
  have ht : (z+m)*(z+n) ≤ (z+(m+n+m*n))*z := by
    nlinarith only [Nat.le_mul_of_pos_right (m*n) hz]
  calc
    _ = (x*z)*(X*z) := by ring
    _ ≤ (y*(z+m))*(Y*(z+n)) := Nat.mul_le_mul h g
    _ = y*Y*((z+m)*(z+n)) := by ring
    _ ≤ y*Y*((z+(m+n+m*n))*z) := Nat.mul_le_mul_left _ ht
    _ = _ := by ring

private lemma Near.pair (h : Near z m x y) (g : Near z n X Y) (hz : 0 < z) :
    Near z (m+n+m*n) (x*X) (y*Y) :=
  ⟨Nat.mul_pos h.pos g.pos, Nat.mul_pos h.pos' g.pos',
   cross hz h.up g.up, cross hz h.down g.down⟩

private lemma ordinary (hs : 2 ≤ s) (hz : z ≤ s) (i : ℕ) :
    Near z 2 (s^i) (sigmaPow s i) := by
  have hs0 : 0 < s := by omega
  have he := mul_sub_one_sigmaPow s i (by omega)
  have hu : (s-1)*sigmaPow s i ≤ s*s^i := by rw [he,pow_succ']; exact Nat.sub_le _ _
  have hle := pow_le_sigma s i
  refine ⟨by positivity, sigmaPow_pos s i, Nat.mul_le_mul hle (by omega), ?_⟩
  have h1 : s-1+1=s := by omega
  have h2 := congrArg (· * sigmaPow s i) h1
  nlinarith only [hu, h2, Nat.mul_le_mul_right (s-z) hle,
    congrArg (· * sigmaPow s i) (Nat.sub_add_cancel hz),
    congrArg (· * s^i) (Nat.sub_add_cancel hz), sigmaPow_le_two_mul_pow (e:=i) hs]

private lemma peeled (hs : 2 ≤ s) (hz : z ≤ sigmaPow s i) :
    Near z 2 (s*s^i) ((s-1)*sigmaPow s i) := by
  have hs0 : 0 < s := by omega
  have he := mul_sub_one_sigmaPow s i (by omega)
  rw [pow_succ'] at he
  have h1 : 0 < s*s^i := by positivity
  have h2 := Nat.le_mul_of_pos_left (sigmaPow s i) (show 0 < s-1 by omega)
  have h3 := sigmaPow_pos s i
  refine ⟨h1,by omega,?_,Nat.mul_le_mul (by omega) (by omega)⟩
  have h4 : s*s^i = (s-1)*sigmaPow s i + 1 := by omega
  rw [h4]
  nlinarith only [hz,h2,Nat.zero_le (sigmaPow s i)]

private lemma separated {a b : ℕ} (h : Near z 80 x y) (he : a*x=b*y) (hne : a ≠ b) :
    z ≤ 80*a := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hu := Nat.mul_le_mul_left a h.up
    rw [← mul_assoc,he] at hu
    have hh : b*z ≤ a*(z+80) := by
      apply Nat.le_of_mul_le_mul_left _ h.pos'
      nlinarith only [hu]
    nlinarith only [hh, Nat.mul_le_mul_right z (show a+1 ≤ b by omega)]
  · have hu := Nat.mul_le_mul_left b h.down
    rw [← mul_assoc,← he] at hu
    have hh : a*z ≤ b*(z+80) := by
      apply Nat.le_of_mul_le_mul_left _ h.pos
      nlinarith only [hu]
    nlinarith only [hh, hlt, Nat.mul_le_mul_right z (show b+1 ≤ a by omega)]

private lemma stage {c d f g : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hz : 0 < z) (h1 : z ≤ p) (h2 : z ≤ q)
    (hc : Odd c) (hf : Odd f) (hu : Odd U)
    (hx : Near z 2 (c*s^i) (d*sigmaPow s i)) (hy : Near z 2 (f*t^j) (g*sigmaPow t j))
    (he : F p*((q+1)*(sigmaPow s i*(sigmaPow t j*U))) =
      2*(p^2*(q*(s^i*(t^j*M))))) :
    z ≤ 2^8*M*d*g := by
  have h3 := ordinary hp.two_le h1 2
  have h4 := ordinary hq.two_le h2 1
  rw [sigmaPow_two] at h3
  rw [sigmaPow_one,pow_one] at h4
  have hxy := (h3.pair h4 hz).pair (hx.pair hy hz) hz
  have hne : 2*M*d*g ≠ U*c*f := by
    have hodd := Nat.odd_iff.mp ((hu.mul hc).mul hf)
    rw [show 2*M*d*g = 2*(M*d*g) by ring]
    omega
  have hgap : z ≤ 80*(2*M*d*g) := by
    refine separated hxy ?_ hne
    zify at he ⊢
    linear_combination - (c*f*d*g : ℤ) * he
  nlinarith only [hgap,Nat.zero_le (M*d*g)]

private lemma gap_sorted (hp : p.Prime) (hq : q.Prime) (hw : 0 < w)
    (hwp : w ≤ p) (hwq : w ≤ q) (hM : 0 < M) (hU : Odd U)
    (hs : s.Prime) (ht : t.Prime) (hs' : Odd s) (ht' : Odd t)
    (hsi : s < w → w ≤ sigmaPow s i) (htj : t < w → w ≤ sigmaPow t j)
    (he : F p*((q+1)*(sigmaPow s i*(sigmaPow t j*U))) =
      2*(p^2*(q*(s^i*(t^j*M))))) (hst : s ≤ t) :
    w ≤ 2^32*M^4 := by
  have hs0 := hs.pos
  have ht0 := ht.pos
  have h0 : min w s ≤ 2^8*M := by
    have a := ordinary hs.two_le (min_le_right w s) i
    have b := ordinary ht.two_le ((min_le_right w s).trans hst) j
    have hc := stage (c:=1) (d:=1) (f:=1) (g:=1) hp hq (lt_min hw hs0)
      ((min_le_left _ _).trans hwp) ((min_le_left _ _).trans hwq)
      odd_one odd_one hU (by simpa using a) (by simpa using b) he
    simpa using hc
  apply le_of_W_le (by positivity)
  simp (disch := positivity) only [W_mul,W_pow,Nat.cast_ofNat]
  by_cases hsw : s < w
  · rw [min_eq_right hsw.le] at h0
    have h1 : min w t ≤ 2^8*M*s := by
      have a := peeled hs.two_le ((min_le_left w t).trans (hsi hsw))
      have b := ordinary ht.two_le (min_le_right w t) j
      have hc := stage (f:=1) (g:=1) hp hq (lt_min hw ht0)
        ((min_le_left _ _).trans hwp) ((min_le_left _ _).trans hwq)
        hs' odd_one hU a (by simpa using b) he
      rw [mul_one] at hc
      exact hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    by_cases htw : t < w
    · rw [min_eq_right htw.le] at h1
      have h2 := stage hp hq hw hwp hwq hs' ht' hU (peeled hs.two_le (hsi hsw))
        (peeled ht.two_le (htj htw)) he
      have h3 : w ≤ 2^8*M*s*t := h2.trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _))
      weigh [h0,h1,h3]
    rw [min_eq_left (le_of_not_gt htw)] at h1
    weigh [h0,h1,(show 1 ≤ M from hM)]
  rw [min_eq_left (le_of_not_gt hsw)] at h0
  weigh [h0,(show 1 ≤ M from hM)]

/-- The exponent 0 may be used as an empty slot, with base at least w. -/
lemma gap (hp : p.Prime) (hq : q.Prime) (hw : 0 < w)
    (hwp : w ≤ p) (hwq : w ≤ q) (hM : 0 < M) (hU : Odd U)
    (hs : s.Prime) (ht : t.Prime) (hs' : Odd s) (ht' : Odd t)
    (hsi : s < w → w ≤ sigmaPow s i) (htj : t < w → w ≤ sigmaPow t j)
    (he : F p*((q+1)*(sigmaPow s i*(sigmaPow t j*U))) =
      2*(p^2*(q*(s^i*(t^j*M))))) : w ≤ 2^32*M^4 := by
  rcases le_total s t with h|h
  · exact gap_sorted hp hq hw hwp hwq hM hU hs ht hs' ht' hsi htj he h
  exact gap_sorted hp hq hw hwp hwq hM hU ht hs ht' hs' htj hsi
    (by rw [mul_left_comm (sigmaPow t j),mul_left_comm (t^j)]; exact he) h

end PrimeBounds
