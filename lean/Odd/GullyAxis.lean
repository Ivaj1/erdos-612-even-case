import Odd.GullyTile

/-! One coordinate calculation for all translated windows. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open E612.Words Board
set_option maxHeartbeats 2600000
variable {a b i x z n : ℕ}

def grid (b : ℕ) : Bool :=
  let n := span b
  let T := axes b
  T.X n + T.Y n * width b == stairs n &&
    blank n (ge n (T.X n) (onesAt n (width b)))

theorem position (hx : x<width b) (hz : z < rows) : x+width b*z < span b := by
  have l := Nat.mul_le_mul_left (width b) hz
  unfold span
  rw [Nat.mul_succ] at l
  omega

theorem smallSpan (h : Bounds a b) : span b < B := by
  have := h.high
  unfold span width rows B
  omega

theorem coord (bounds : Bounds a b) (ok : grid b = true) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X (span b)) (x+width b*z)=x ∧ dig ((axes b).Y (span b)) (x+width b*z)=z := by
  have w : width b ≤ 2870 := by have := bounds.high;unfold width;omega
  have ix := position hx hz
  simp only [grid,Bool.and_eq_true,beq_iff_eq] at ok
  have h := erased ok.2 ix
  rw [flag_ge ((axes b).hX _) (flag_const _ _) (by intro j hj;have := (axes b).bX hj;unfold H;omega)
    (by intro j hj;unfold H;omega) ix] at h
  have g := (((axes b).hX (span b)).add (((axes b).hY _).mul (width b))).get
    (by intro j hj;have := Nat.mul_le_mul ((axes b).bY hj) w;have := (axes b).bX hj;unfold B;omega) ix
  rw [ok.1,←pack_stairs,dig_pack (fun j hj => lt_trans hj (smallSpan bounds)) ix] at g
  have e : z=dig ((axes b).Y (span b)) (x+width b*z) := by
    rcases lt_trichotomy z (dig ((axes b).Y (span b)) (x+width b*z)) with l|l|l
    · have lt := Nat.mul_le_mul_right (width b) l
      rw [Nat.succ_mul,Nat.mul_comm z] at lt
      omega
    · exact l
    · have lt := Nat.mul_le_mul_right (width b) l
      rw [Nat.succ_mul,Nat.mul_comm z] at lt
      omega
  rw [←e,Nat.mul_comm z] at g
  exact ⟨by omega,e.symm⟩


theorem localXY (h : Bounds a b) (ok : grid b = true)
    (hi : x+width b*z<n) (hx : x<width b) (hz : z < rows) :
    dig ((axes b).X n) (x+width b*z) = x ∧ dig ((axes b).Y n) (x+width b*z) = z := by
  have hc : x+width b*z+0 < span b := position hx hz
  have d := slice (x:=(axes b).xs) (by decide : 4095<B) hi hc
  have f := slice (x:=(axes b).ys) (by decide : 4095<B) hi hc
  simpa [X,Y,shift] using And.intro (d.trans (coord h ok hx hz).1) (f.trans (coord h ok hx hz).2)
end E612.Odd.Cross.Strip.Slab.Gully
