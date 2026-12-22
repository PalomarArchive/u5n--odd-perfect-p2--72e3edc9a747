module

public import PrimeBounds.Pair

@[expose] public section

/-! Removing three prime powers at once. Strict increase of the divisor sum
separates the two residual integers even when the Euler prime is in the rest. -/

namespace PrimeBounds
open Finset
variable {a b c i j k R S : ℕ}

lemma pow_lt_sigma (a : ℕ) (hi : 0 < i) : a^i < sigmaPow a i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [sigmaPow,sum_range_succ]
  exact Nat.lt_add_of_pos_left (sigmaPow_pos a m)

lemma three_rest (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a < b) (hbc : b < c)
    (hi : 0 < i) (hR : 0 < R)
    (he : sigmaPow b j * (sigmaPow c k * (sigmaPow a i * S)) =
      2*(b^j*(c^k*(a^i*R)))) :
    a ≤ 2^8*R ∧ S ≤ 2*R := by
  have ha0 := ha.pos
  have hb0 := hb.pos
  have hc0 := hc.pos
  let X := b^j*c^k*a^i
  let Y := sigmaPow b j*sigmaPow c k*sigmaPow a i
  have hx : 0 < X := by unfold X; positivity
  have he' : 2*R*X = S*Y := by unfold X Y; nlinarith only [he]
  have hlt : X < Y := by
    refine (Nat.mul_lt_mul_of_pos_left (pow_lt_sigma a hi)
      (show 0 < b^j*c^k by positivity)).trans_le ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (pow_le_sigma b j) (pow_le_sigma c k))
  have hne : 2*R ≠ S := by
    rintro rfl
    exact (Nat.mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2*R)).ne he'
  have h1 := (ordinary hb.two_le hab.le j).pair
    (ordinary hc.two_le (hab.trans hbc).le k) ha0
  have h2 : Near a 26 X Y := h1.pair (ordinary ha.two_le le_rfl i) ha0
  have h3 : Near a 80 X Y := ⟨hx,h2.pos',
    h2.up.trans (Nat.mul_le_mul_left _ (by omega)),
    h2.down.trans (Nat.mul_le_mul_left _ (by omega))⟩
  have hg := separated h3 he' hne
  refine ⟨by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hx
  exact (Nat.mul_le_mul_left S hlt.le).trans_eq he'.symm

end PrimeBounds
