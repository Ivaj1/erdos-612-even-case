import Odd.GullyCode
import Odd.SlabSound

/-! Read any subrectangle of the stream with balanced concatenation.
The row origin is the same throughout the entire proof. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open E612.Words
set_option maxHeartbeats 3200000
variable {s : Stream} {a b c x z h i y j n : ℕ}

theorem modDig (hi : i<n) : dig (x % (1 <<< (24*n))) i = dig x i := by
  have d := pow_dvd_pow B (show 1 ≤ n-i by omega)
  rw [pow_one] at d
  rw [shift_eq,dig_eq,show B^n=B^i*B^(n-i) by rw [← pow_add,Nat.add_sub_of_le hi.le],
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d,dig_eq]

theorem appendLt (h₁ : x < B^i) (h₂ : y < B^j) :
    x+(y <<< (24*i)) < B^(i+j) := by
  rw [Nat.shiftLeft_eq,Nat.pow_mul]
  change x+y*B^i < _
  rw [pow_add,mul_comm (B^i)]
  have e := Nat.mul_le_mul_right (B^i) h₂
  rw [Nat.succ_mul] at e
  omega

theorem leftDig (hi : i<n) : dig (x+(y <<< (24*n))) i = dig x i := by
  rw [← modDig hi,Nat.shiftLeft_eq,shift_eq, Nat.pow_mul]
  change dig ((x+y*B^n)%B^n) i=_
  rw [Nat.add_mul_mod_self_right,← shift_eq,modDig hi]

theorem rightDig (small : x < B^n) :
    dig (x+(y <<< (24*n))) (i+n) = dig y i := by
  rw [← dig_right,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.pow_mul]
  change dig ((x+y*B^n)/B^n) i=_
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos bpos),Nat.div_eq_of_lt small,zero_add]

namespace Stream

def atCell (s : Stream) (b x z : ℕ) :=
  dig (s.page b (z/rows)) (x + width b * (z%rows))

theorem readCell (hx : x<width b) {X Z : ℕ}
    (e : X+width b*(Z%rows)+i=x+width b*y) (u : y < 2*rows)
    (r : z=Z/rows*rows+y) :
    dig (s.read b X Z) i = s.atCell b x z := by
  unfold read atCell
  dsimp only
  rw [dig_right,add_comm i,e,r]
  have h : (Z/rows*rows+y)/rows = Z/rows+y/rows := by
    rw [mul_comm,Nat.mul_add_div (by unfold rows;decide)]
  rw [h,mul_comm (Z/rows) rows,Nat.mul_add_mod]
  by_cases a : y < rows
  · rw [Nat.div_eq_of_lt a,add_zero,Nat.mod_eq_of_lt a]
    have k := Nat.mul_le_mul_left (width b) a
    rw [Nat.mul_succ] at k
    rw [leftDig (show x+width b*y < span b by unfold span;omega)]
  · have small : s.page b (Z/rows) < B^(span b) := by
      unfold page
      rw [shift_eq]
      exact Nat.mod_lt _ (Nat.pow_pos bpos)
    rw [show y=rows*1+(y-rows) by omega,Nat.mul_add_div (by unfold rows;decide),
        Nat.mul_add_mod, Nat.div_eq_of_lt (by omega : y-rows < rows), add_zero,
        Nat.mod_eq_of_lt (by omega : y-rows < rows),mul_one,Nat.mul_add,
        show x+(width b*rows+width b*(y-rows))=x+width b*(y-rows)+span b by unfold span;omega,
        rightDig small]

theorem window {X Z : ℕ} (hx : x<width b) (hy : y≤rows)
    (eq : X+i=x+width b*y) :
    dig (s.read b X Z) i = s.atCell b x (Z+y) := by
  have r : Z%rows < rows := Nat.mod_lt _ (by unfold rows;decide)
  apply readCell (y:=Z%rows+y) hx
  · rw [mul_add];omega
  · omega
  have := Nat.mod_add_div Z rows
  rw [mul_comm (Z/rows)];omega

theorem readTag (e : dig (s.read b x z) i = s.atCell b c y) :
    flag (s.read b x z) i ↔ (s.atCell b c y).testBit 23 = true := by
  rw [← e]
  unfold dig B flag
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp

def val (s : Stream) (b x z : ℕ) := s.atCell b x z &&& 262143

theorem readPrice (hi : i<n) (e : dig (s.read b x z) i = s.atCell b c y) :
    dig (cut n 262143 (s.read b x z)) i = s.val b c y := by
  rw [cut,dig_and,e,(Has.const n 262143).get (by intros;decide) hi]
  rfl

def rate (s : Stream) (a b x z : ℕ) : ℚ :=
  if x<width b ∧ z<width b then ((s.val b x z:ℚ)-131072)/a else 0
end Stream
end E612.Odd.Cross.Strip.Slab.Gully
