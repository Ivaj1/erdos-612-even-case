import ReefUnit
namespace E612.Port
open Beam Reef Bridge
set_option maxHeartbeats 8500000
variable {r A B c u : Int}

theorem entitled (hr : 16≤r) (A B : Int) :
    bonus r A B≤Beam.reserve r A B := by
  have t : tunnel r A B≤reach r A B := by unfold tunnel reach;omega
  have :=Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr t)
    (show 0≤((r:Rat)-1)/2 by have :=Rat.intCast_le_intCast.mpr hr;grind)
  unfold Beam.reserve bonus room pledge
  simp only [Rat.max_def,Rat.min_def];grind

theorem limit (hr : 16≤r) (h : 2*(A-B)+2*tunnel r A B≤(3*r-1)*c) :
    tag r A B+tunnel r A B≤c := by
  have t:=entitled hr A B
  have v:=form hr A B
  have f : need r A B+need r A B≤((c-tunnel r A B:Int):Rat) := by
    apply Rat.le_of_mul_le_mul_left _ (positive hr)
    have :=Rat.intCast_le_intCast.mpr h
    unfold bonus at t;grind
  have :=subround f
  unfold tag;omega

theorem uniform (hr : 16≤r) (h : 1≤B) :
    tag r A B+tunnel r A B≤10 := by
  apply limit hr
  unfold tunnel;omega

theorem ninth (hr : 16≤r) (h : r≤4*B+87) :
    tag r A B+tunnel r A B≤9 := by
  apply limit hr
  unfold tunnel;omega

theorem distance (hr : 16≤r) (a : B≤A) (b : 1≤B)
    (h : u≤tag r A B) :
    14*r-58+u≤A+B ∨ 27*r-64+u≤2*A+B ∨ 27*r-103+2*u≤A+2*B := by
  have :=uniform (A:=A) hr b
  unfold tunnel at this;omega
end E612.Port
