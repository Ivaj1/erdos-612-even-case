import HillCycle
namespace E612.Reef
open Bridge Harbor Link Hill
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r A B : Int} {i j n k m : Nat} {a u : Harbor.Seq}

def twice (z : Rat) := z.floor - (-z).floor

theorem subround {x y : Rat} {c : Int} (h : x+y≤(c:Rat)) :
    twice x+twice y≤2*c := by
  have l := Rat.floor_monotone (show x≤-y+(c:Rat) by grind)
  have t := Rat.floor_monotone (show y≤-x+(c:Rat) by grind)
  rw [Rat.floor_add_intCast] at l t
  unfold twice
  omega

theorem superround {x y : Rat} {c : Int} (h : (c:Rat)≤x+y) :
    2*c≤twice x+twice y := by
  have := subround (c := -c) (x := -x) (y := -y) (by grind)
  unfold twice at *
  simp only [Rat.neg_neg] at this
  omega

theorem above {x : Rat} {c : Int} (h : x<(c:Rat)) : twice x≤2*c-1 := by
  have t := Rat.floor_lt_iff.mpr h
  have l := Rat.le_floor_iff.mpr (show ((-c:Int):Rat)≤-x by grind)
  unfold twice;omega

def need (r A B : Int) : Rat :=
  ((A:Rat)-B-3*Beam.reserve r A B)/(3*(r:Rat)-1)

def tag (r A B : Int) := twice (need r A B)
def enter (r : Int) (a : Harbor.Seq) (i : Nat) := tag r (a (i+1)) (a i)
def leave (r : Int) (a : Harbor.Seq) (i : Nat) := tag r (a i) (a (i+1))

theorem form (hr : 16≤r) (A B : Int) :
    (3*(r:Rat)-1)*need r A B=(A:Rat)-B-3*Beam.reserve r A B := by
  have := Rat.intCast_le_intCast.mpr hr
  unfold need
  have := Rat.div_mul_cancel (a:=(A:Rat)-B-3*Beam.reserve r A B) (b:=3*(r:Rat)-1) (by grind)
  grind

theorem positive (hr : 16≤r) : 0<3*(r:Rat)-1 := by
  have := Rat.intCast_le_intCast.mpr hr;grind

theorem tagBound (hr : 16≤r) (e : sector r A B) : tag r A B≤7 := by
  have h := (Beam.money hr A B).1
  have g := exactSlack r A B
  have := form hr A B
  have := Rat.intCast_le_intCast.mpr hr
  have t := Rat.intCast_le_intCast.mpr (show 0≤slack r A B by
    unfold sector at e;unfold slack;omega)
  have b : need r A B<((4:Int):Rat) := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (positive hr))
    grind
  exact above b

theorem enterBound (hr : 16≤r) (l : chooseMark r a i) : enter r a i≤7 ∧ leave r a i≤7 :=
  ⟨tagBound hr l,tagBound hr (by unfold chooseMark sector at l;unfold sector;omega)⟩

theorem reserveTag (hr : 16≤r) {c : Int} (h : 2*c≤tag r A B) :
    (3*(r:Rat)-1)*c+3*Beam.reserve r A B≤(A:Rat)-B := by
  have k : (c:Rat) ≤ need r A B := by
    by_cases f : need r A B < (c:Rat)
    · have := above f
      unfold tag at h; omega
    grind
  have := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt (positive hr))
  have := form hr A B;grind
end E612.Reef
