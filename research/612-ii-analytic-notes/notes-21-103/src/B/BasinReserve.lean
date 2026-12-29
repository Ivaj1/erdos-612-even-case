import BasinBill
import BasinCredit
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


open Endpoint
theorem belowZero (hr : 80≤r) (low' : 13*r≤A+B) (high : 2*(A+B)≤27*r-10)
    (thin : 4*B≤5*r) (d : 2*A+B≤27*r-63) (b : 1≤B) :
    Reef.tag r A B<0 := by
  have g:=budgetFloor hr low' high thin d b
  have h:=Rat.intCast_le_intCast.mpr hr
  have a : 19*((r:Rat)-1)≤4*Beam.room r A B := by
    have := nn (show 0≤(r:Rat)-1 by grind) (Rat.intCast_le_intCast.mpr
      (show 0≤Beam.reach r A B-31 by unfold Beam.reach;omega))
    unfold Beam.room Beam.pledge;simp only [Rat.max_def];grind
  have e : 19*((r:Rat)-1)≤4*Bridge.stock r A B := by
    have pv : 19*((r:Rat)-1)≤4*Bridge.provision 9 r A B (Bridge.gate r A B) := by
      have u : (19:Rat)≤max 0 (Bridge.budget 9 r A B (Bridge.gate r A B)) := by
        simp only [Rat.max_def];grind
      have := Rat.mul_le_mul_of_nonneg_left u (show 0≤(r:Rat)-1 by grind)
      unfold Bridge.provision;grind
    unfold Bridge.stock
    rw [ite_eq_left (by omega)]
    rw [Rat.max_def];split <;> grind
  have f : 19*((r:Rat)-1)≤4*Beam.reserve r A B := by
    unfold Beam.reserve;simp only [Rat.min_def,Rat.max_def];grind
  by_cases u : Reef.tag r A B<0
  · exact u
  have :=Reef.reserveTag (by omega : 16≤r) (A:=A) (B:=B) (c:=0) (by omega)
  have :=Rat.intCast_le_intCast.mpr high;have :=Rat.intCast_le_intCast.mpr b;grind

theorem deep (hr : 80≤r) (b : 1≤B) (h : A+B≤13*r) :
    Reef.tag r A B<0 := by
  have w:=water (A:=A) (by omega : 16≤r) b
  have :=Rat.intCast_le_intCast.mpr hr
  have :=Rat.intCast_le_intCast.mpr b
  have :=Rat.intCast_le_intCast.mpr h
  have :=nn (show 0≤(r:Rat)-1 by grind) (show 0≤27*(r:Rat)-38-2*A-2*B-42 by grind)
  by_cases u : Reef.tag r A B<0
  · exact u
  have :=Reef.reserveTag (by omega : 16≤r) (A:=A) (B:=B) (c:=0) (by omega)
  grind

theorem rule80 (t : Below 80 A B 465 112 h N h) (e : sector 80 A B) (b : 1≤B) :
    Reef.tag 80 A B<2*(h-15) := by
  by_cases j : 2*(h-15)≤Reef.tag 80 A B
  · obtain ⟨i,d,l,u,f⟩:=start80 t e b j
    have :=belowZero (by decide : (80:Int)≤80) l (by omega) (by omega) (by omega) b
    omega
  omega

theorem paid80 (t : Below 80 A B 465 112 h N h) (e : sector 80 A B) (b : 1≤B) :
    Bank.share (262-257) (268-251) (5+16+5-27) (2*(h-15)-Reef.tag 80 A B) := by
  have :=rule80 t e b;unfold Bank.share;omega
end E612.Basin
