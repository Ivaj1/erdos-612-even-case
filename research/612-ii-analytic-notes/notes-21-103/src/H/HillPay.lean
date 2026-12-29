import HillStep
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Beam
theorem water (hr : 16≤r) (hb : 1≤B) :
    ((r:Rat)-1)*((27*(r:Rat)-9-2*A-2*B)-29) ≤ 8*reserve r A B := by
  have ph := (money hr A B).2.2
  have rp : 0≤((r:Rat)-1) := by have := Rat.intCast_le_intCast.mpr hr;grind
  by_cases cut : 27*r-9-2*A-2*B≤29
  · have := nn rp (Rat.intCast_le_intCast.mpr (show 0≤29-(27*r-9-2*A-2*B) by omega))
    grind
  have t : ((r:Rat)-1)*((27*(r:Rat)-9-2*A-2*B)-29) ≤ 8*room r A B := by
    have a : 27*r-9-2*A-2*B-29≤reach r A B := by unfold reach;omega
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a) rp
    have := nn rp (Rat.intCast_le_intCast.mpr (show 0≤reach r A B by unfold reach;omega))
    unfold room pledge;simp only [Rat.max_def];grind
  have h : ((r:Rat)-1)*((27*(r:Rat)-9-2*A-2*B)-29) ≤ 8*Water.supply 9 r A B := by
    have := (Harbor.scaling hr).1
    have j : (27*(r:Rat)-9-2*A-2*B)-29 ≤ 2*max 0 (Water.level 9 r A B) := by
      unfold Water.level;simp only [Rat.max_def];grind
    have := Rat.mul_le_mul_of_nonneg_left j rp
    unfold Water.supply;grind
  have v : Water.supply 9 r A B ≤ stock r A B := by
    unfold stock
    rw [ite_eq_left (by omega)]
    unfold Pilot.top Spray.top Water.top
    simp only [Rat.max_def];grind
  unfold reserve;simp only [Rat.max_def,Rat.min_def];grind

def spare (r : Int) := min (r-4) (3*r-78)

theorem core (hr : 26≤r) :
    25*(20*r-29) ≤ 2*(3*r-1)*(goal r-r-38-spare r) := by
  unfold goal spare
  by_cases h : r≤38
  · have := Int.mul_le_mul_of_nonneg_left
      (show 81≤min (2*r+118) (4*r+41)-r-38-min (r-4) (3*r-78) by omega)
      (show 0≤2*(3*r-1) by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_left
    (show 84≤min (2*r+118) (4*r+41)-r-38-min (r-4) (3*r-78) by omega)
    (show 0≤2*(3*r-1) by omega)
  omega

theorem terminal (hr : 26≤r) (hb : 1≤B) :
    75*reserve r A B+(3*(r:Rat)-1)*toll r A B ≥
       25*((A:Rat)-B)+(3*(r:Rat)-1)*spare r := by
  have p := (money (show 16≤r by omega) A B).1
  have h := water (A:=A) (by omega : 16≤r) hb
  have cr := Rat.intCast_le_intCast.mpr (core hr)
  have h1 := Rat.intCast_le_intCast.mpr (show cut r A B≤27*r-9-2*A-B by unfold cut;omega)
  have h2 := Rat.intCast_le_intCast.mpr (show cut r A B≤27*r-9-2*A-2*B+(r+1) by unfold cut;omega)
  have h3 := Rat.intCast_le_intCast.mpr (show goal r-cut r A B≤toll r A B by unfold toll;omega)
  have rr := Rat.intCast_le_intCast.mpr hr
  have := Rat.mul_le_mul_of_nonneg_left h3 (show 0≤3*(r:Rat)-1 by grind)
  by_cases b : cut r A B≤r+38
  · have := nn (show 0≤2*(3*(r:Rat)-1)-25 by grind)
      (Rat.intCast_le_intCast.mpr (show 0≤r+38-cut r A B by omega))
    unfold pledge at p;simp only [Rat.max_def] at p;grind
  have := nn (show 0≤75*((r:Rat)-1)-8*(3*(r:Rat)-1) by grind)
    (Rat.intCast_le_intCast.mpr (show 0≤cut r A B-r-38 by omega))
  have := Rat.mul_le_mul_of_nonneg_left h2 (show 0≤(r:Rat)-1 by grind)
  have := Rat.intCast_le_intCast.mpr hb
  have := Rat.intCast_le_intCast.mpr (show 0≤cut r A B-r-38 by omega)
  grind

end E612.Hill
