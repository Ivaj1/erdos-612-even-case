import Odd.HexShift

/-! Estimate each three-unit increment by the slope at its starting point.
The index is monotone along a line. Its total change on a row is at most two. -/
namespace E612.Odd.Hex
open Grid
open Joint (Sheet)
set_option maxHeartbeats 1800000

def elev (P : Surface) (m y z : ℤ) := height P m y z + 65536*z
def orient (up : Bool) (x : ℤ) := if up then x else -x
def floorStep (up : Bool) : ℤ := if up then 100269 else -393213

variable {ρ : Plan} {m : ℤ}

theorem tick (T : Sheet ρ.s) (hm : 0 < m) (y z w : ℤ) (up : Bool)
    (hw : w = z + orient up 3) :
    floorStep up ≤ elev T.P m y w-elev T.P m y z ∧
    orient up 3*(65536+slope T.P (y/m) (idx m y z)) ≤
      elev T.P m y w-elev T.P m y z +
      292944*(orient up (idx m y w)-orient up (idx m y z)) := by
  let S := fun i => 65536+slope T.P (y/m) i
  have bounds (a b) (ab : a ≤ b) (h : b-a=3) :
      3*33423 ≤ elev T.P m y b-elev T.P m y a ∧
      elev T.P m y b-elev T.P m y a ≤ 3*131071 ∧
      (idx m y a=idx m y b → elev T.P m y b-elev T.P m y a = 3*S (idx m y a)) := by
    have low := sum_lower T.P hm y a b 65536 33423 1 ab (fun l _ _ => by
      simpa only [one_mul] using (T.slope (y/m) l).1)
    have high := sum_lower T.P hm y a b 65536 (-131071) (-1) ab (fun l _ _ => by
      have := (T.slope (y/m) l).2
      omega)
    unfold elev
    refine ⟨by omega,by omega,?_⟩
    intro same
    have l := sum_lower T.P hm y a b 65536 (S (idx m y a)) 1 ab (by
      intro i h₁ h₂
      rw [show i=idx m y a by omega,one_mul])
    have u := sum_lower T.P hm y a b 65536 (-S (idx m y a)) (-1) ab (by
      intro i h₁ h₂
      rw [show i=idx m y a by omega,neg_one_mul])
    rw [h] at l u
    omega
  have hS : 33423 ≤ S (idx m y z) ∧ S (idx m y z) ≤ 131071 := T.slope _ _
  change _ ∧ orient up 3 * S (idx m y z) ≤ _
  cases up <;> simp only [orient, floorStep, Bool.false_eq_true, ite_false, ite_true] at hw ⊢
  · obtain ⟨lo,hi,e⟩ := bounds w z (by omega) (by omega)
    rcases (idx_mono hm y (show w ≤ z by omega)).eq_or_lt with a|a
    · have he := e a
      rw [a] at he
      omega
    omega
  obtain ⟨lo,hi,e⟩ := bounds z w (by omega) (by omega)
  rcases (idx_mono hm y (show z ≤ w by omega)).eq_or_lt with a|a
  · have he := e a
    omega
  omega

def ticks (ρ : Plan) (w : ℕ) := 2848*ρ.s.distance w
def up (ρ : Plan) (w : ℕ) : Bool := decide (ρ.s.t ≤ w)

theorem tick_scale (ρ : Plan) (w : ℕ) :
    (ticks ρ w:ℤ)*orient (up ρ w) 3 = 8544*((w:ℤ)-ρ.s.t) := by
  unfold ticks Joint.Spec.distance up orient
  split <;> simp_all only [decide_eq_true_eq] <;> omega

def label {s : Joint.Spec} (T : Sheet s) (m y z : ℤ) (w : ℕ) :=
  T.G (y/m) (idx m y z) (min (36:ℤ) w)

def val (T : Sheet ρ.s) (r c e u : ℕ) (a b : ℤ) :=
  let m := Mesh.unit ρ.params r
  let x := trans ρ c a
  let y := trans ρ e b
  height T.P m x y + 8544*label T m x y u

end E612.Odd.Hex
