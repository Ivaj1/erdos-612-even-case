import Odd.PortFrame
import Odd.Orbit

/-! A charge for passages from one median to the next. The order x ≤ y
is only used inside each triple. No ordering of the third width is needed. -/
namespace E612.Odd.Port
open Scalar Finset
set_option maxHeartbeats 2600000
variable {r d t n x y z p q w i k : ℕ} {a u : ℕ → ℕ}

theorem gate (hr : 2 ≤ r) (hd : d=t*(3*r-1)) (higher : t<q)
    (hp : 0<p) (eq : x+y+z=d+q) (xy : x≤y)
    (left : x*q+y*p ≤ 2*r*p*q) (right : y*w+z*q ≤ 2*r*q*w) :
    3*t < 2*q ∨ 3*t*(p+q) < 2*q*(2*p+w) ∨ 2*q < w := by
  have bal : d+t=3*r*t := by
    rw [hd,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤3*r)]
    ring
  have high : 3*r*t < x+y+z := by omega
  have hq : 0<q := by omega
  have small : y ≤ 2*r*q := by
    apply Nat.le_of_mul_le_mul_right _ hp
    linarith only [left,Nat.zero_le (x*q)]
  by_cases le : p+w ≤ q
  · left
    have aux := Nat.mul_le_mul_left (2*r*q-y) le
    rw [Nat.sub_mul,Nat.sub_mul] at aux
    have h₂ := Nat.mul_le_mul_right q small
    have aux₂ := Nat.sub_add_cancel h₂
    rw [Nat.sub_le_iff_le_add] at aux
    have less := Nat.mul_lt_mul_of_pos_right high hq
    apply Nat.lt_of_mul_lt_mul_left (a:=r*q)
    linarith only [less,left,right,aux,aux₂]
  right
  by_cases big : 2*q < w
  · exact .inr big
  left
  have hl := Nat.mul_le_mul_left (2*q-w) left
  rw [Nat.sub_mul,Nat.sub_mul] at hl
  have hi := Nat.mul_le_mul_right (2*r*p*q) (not_lt.mp big)
  have hl₂ := Nat.sub_add_cancel hi
  rw [Nat.sub_le_iff_le_add] at hl
  have he := Nat.mul_le_mul_left (p+q) right
  have hz := Nat.mul_le_mul_left (p+w-q) xy
  have hy := Nat.mul_le_mul_right y (not_le.mp le).le
  have hz₂ := Nat.sub_add_cancel hy
  rw [Nat.sub_mul,Nat.sub_mul,Nat.sub_le_iff_le_add] at hz
  have heq := congrArg (fun z => q*z) hz₂
  have hm := Nat.mul_le_mul_left q hz
  have lt := Nat.mul_lt_mul_of_pos_right high (show 0<q*(p+q) by positivity)
  apply Nat.lt_of_mul_lt_mul_left (a:=r*q)
  linarith only [hl,he,hm,lt,hl₂,heq]

/-- At t=9 the local test deliberately leaves four thin triples out. -/
def Sector (t x y p q w : ℕ) :=
  x ≤ y ∧ t < q ∧ p ≤ q+1 ∧ (t=9 → q=14 → w=1 → 5 ≤ p)

theorem charge (ht : t=8 ∨ t=9) (hp : 0<p) (hw : 0<w)
    (f : Sector t x y p q w)
    (g : 3*t < 2*q ∨ 3*t*(p+q) < 2*q*(2*p+w) ∨ 2*q < w) :
    186*t ≤ 12*p+111*q+63*w := by
  obtain ⟨_,h,b,thin⟩ := f
  by_contra! loss
  have hi : q ≤ 14 := by omega
  have lo : 9 ≤ q := by omega
  have hw' : w ≤ 11 := by omega
  rcases ht with rfl|rfl <;> interval_cases q <;> norm_num at g <;> first | omega | interval_cases w <;> omega

theorem deposit (hr : 193 ≤ r) (ht : t=8 ∨ t=9) (hd : d=t*(3*r-1))
    (h : Word (2*r) d n a u) (i : ℕ)
    (f : Sector t (a i) (a (i+1)) (u i) (u (i+1)) (u (i+2))) :
    186*t ≤ 12*u i+111*u (i+1)+63*u (i+2) :=
  charge ht (h.full _) (h.full _) f
    (gate (by omega) hd f.2.1 (h.full _) (h.eq i) f.1 (h.pair i) (h.pair (i+1)))

end E612.Odd.Port
