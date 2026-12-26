import Odd.SlabRange

/-! One global coordinate and value array. A slice reads exactly the
same entry at every occurrence of a cut. -/
namespace E612.Odd.Cross.Strip.Slab
open E612.Words
set_option maxHeartbeats 4000000
variable {T : Board} {a b i j x z n : ℕ}

theorem smallArea (h : Bounds a b) : area b < B := by
  have hi := h.high
  have t : width b ≤ 2870 := by unfold width;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul t t) (by decide)

theorem index (hx : x<width b) (hz : z<width b) : x+width b*z < area b := by
  have p := Nat.mul_le_mul_left (width b) hz
  unfold area
  rw [Nat.mul_succ] at p;omega

theorem erased {v : ℕ} (h : blank n v = true) (hi : i<n) : ¬ flag v i :=
  clear (eq_of_beq h) hi

theorem flag_const (n v : ℕ) : Has n (onesAt n v) (fun _ => v) := Has.const n v

namespace Board
theorem hX (T : Board) (n : ℕ) : Has n (T.X n) (dig (T.X n)) := has_cut _ _ (by decide)
theorem hY (T : Board) (n : ℕ) : Has n (T.Y n) (dig (T.Y n)) := has_cut _ _ (by decide)
theorem hV (T : Board) (n j : ℕ) : Has n (T.V n j) (dig (T.V n j)) := has_cut _ _ (by decide)
theorem bX (T : Board) (l : i<n) : dig (T.X n) i ≤ 4095 := cut_le _ (by decide) l
theorem bY (T : Board) (l : i<n) : dig (T.Y n) i ≤ 4095 := cut_le _ (by decide) l
theorem bV (T : Board) (j : ℕ) (l : i<n) : dig (T.V n j) i ≤ 262143 := cut_le _ (by decide) l

theorem loc (bounds : Bounds a b) (ok : T.axes b = true) (hx : x<width b) (hz : z<width b) :
    dig (T.X (area b)) (x+width b*z)=x ∧ dig (T.Y (area b)) (x+width b*z)=z := by
  have w : width b ≤ 2870 := by have := bounds.high;unfold width;omega
  have ix := index hx hz
  simp only [axes,Bool.and_eq_true,beq_iff_eq] at ok
  have h := erased ok.2 ix
  rw [flag_ge (T.hX _) (flag_const _ _) (by intro j hj;have := T.bX hj;unfold H;omega)
    (by intro j hj;unfold H;omega) ix] at h
  have g := ((T.hX (area b)).add ((T.hY _).mul (width b))).get
    (by intro j hj;have := Nat.mul_le_mul (T.bY hj) w;have := T.bX hj;unfold B;omega) ix
  rw [ok.1,←pack_stairs,dig_pack (fun j hj => lt_trans hj (smallArea bounds)) ix] at g
  have e : z=dig (T.Y (area b)) (x+width b*z) := by
    rcases lt_trichotomy z (dig (T.Y (area b)) (x+width b*z)) with l|l|l
    · have lt := Nat.mul_le_mul_right (width b) l
      rw [Nat.succ_mul,Nat.mul_comm z] at lt
      omega
    · exact l
    · have lt := Nat.mul_le_mul_right (width b) l
      rw [Nat.succ_mul,Nat.mul_comm z] at lt
      omega
  rw [←e,Nat.mul_comm z] at g
  exact ⟨by omega,e.symm⟩

theorem slice {c y : ℕ} (small : y<B) (hi : i<n) (hc : i+j<c) :
    dig (cut n y (shift x j)) i = dig (cut c y x) (i+j) := by
  unfold cut shift
  rw [dig_and,dig_and,dig_right,(Has.const n y).get (by intros;exact small) hi,
      (Has.const c y).get (by intros;exact small) hc]
end Board
end E612.Odd.Cross.Strip.Slab
