import HillAfter
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

open Beam
def score (r A B j : Int) : Rat :=
  6*Beam.reserve r A B-2*((A:Rat)-B)+2*(3*(r:Rat)-1)*j

theorem angle (hr : 16≤r) (A B j : Int) :
    ((-21*r-9+cut r A B+2*(3*r-1)*j:Int):Rat) ≤ score r A B j := by
  have := Rat.intCast_le_intCast.mpr (show cut r A B≤27*r-9-2*A-B by unfold cut;omega)
  have p := (money hr A B).1
  unfold pledge at p;unfold score;simp only [Rat.max_def] at p;grind

theorem depth (hr : 16≤r) (hb : 1≤B) (v : 34≤27*r-9-2*A-2*B) (j : Int) :
    ((45*(27*r-9-2*A-2*B-34)+15*(r-1)-8*(A-B)+8*(3*r-1)*j:Int):Rat)
      ≤ 4*score r A B j := by
  have := Rat.intCast_le_intCast.mpr (Int.mul_nonneg (show 0≤r-16 by omega)
      (show 0≤27*r-9-2*A-2*B-34 by omega))
  have := water (A:=A) hr hb
  unfold score;grind

theorem margin (hr : 16≤r) (cap : r≤25) (hb : 1≤B) {j : Int} (pj : 0≤j)
    (c : sector r A B) (h : goal r≤cut r A B+25*j) :
    -33≤score r A B j ∧ ((j≤1 ∨ 4≤j) → 33≤score r A B j) ∧
     (r+110≤cut r A B+25*j → 0≤score r A B j) := by
  have a := angle hr A B j
  unfold goal at h
  have f : 0≤cut r A B := by unfold sector at c;unfold cut;omega
  have q : 4*r+41≤cut r A B+25*j := by omega
  have b : cut r A B≤27*r-9-2*A-2*B+r+1 := by unfold cut;omega
  have d : cut r A B≤27*r-9-2*A-B := by unfold cut;omega
  have w (v : 34≤27*r-9-2*A-2*B) := depth hr hb v j
  by_cases v : 4≤j
  · have := Int.mul_le_mul_of_nonneg_right (show 94≤2*(3*r-1) by omega) (show 0≤j-4 by omega)
    have := Rat.intCast_le_intCast.mpr (show 33≤-21*r-9+cut r A B+2*(3*r-1)*j by
       have := congrArg (fun n => 2*(3*r-1)*n) (show j-4+4=j by omega);grind)
    grind
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · have := w (by omega)
    have := Rat.intCast_le_intCast.mpr (show 132≤45*(27*r-9-2*A-2*B-34)+15*(r-1)-8*(A-B)+8*(3*r-1)*0 by omega)
    grind
  · have := w (by omega)
    have := Rat.intCast_le_intCast.mpr (show 132≤45*(27*r-9-2*A-2*B-34)+15*(r-1)-8*(A-B)+8*(3*r-1)*1 by omega)
    grind
  · have := w (by omega)
    have := Rat.intCast_le_intCast.mpr (show -132≤45*(27*r-9-2*A-2*B-34)+15*(r-1)-8*(A-B)+8*(3*r-1)*2 by omega)
    refine ⟨by grind,by omega,fun u => ?_⟩
    have := Rat.intCast_le_intCast.mpr (show 0≤45*(27*r-9-2*A-2*B-34)+15*(r-1)-8*(A-B)+8*(3*r-1)*2 by omega)
    grind
  have := Rat.intCast_le_intCast.mpr (show -33≤-21*r-9+cut r A B+2*(3*r-1)*3 by omega)
  refine ⟨by grind,by omega,fun u => ?_⟩
  have := w (by omega)
  have := Rat.intCast_le_intCast.mpr (show 0≤45*(27*r-9-2*A-2*B-34)+15*(r-1)-8*(A-B)+8*(3*r-1)*3 by omega)
  grind

end E612.Hill
