import BasinTile
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


open Pilot Endpoint
theorem value {P : Int} {K : Rat} (h : 38≤P) (u : 300≤K) (v : K≤729) :
    98≤costQ 9 P K (optimum 9 P K) := by
  let j := optimum 9 P K
  have b : 6≤j := (scan (T:=9) (P:=P) (n:=6) (by decide) (Or.inl rfl) 13 (by decide) v).1
  have e := Harbor.pos (show 1≤j by omega)
  have f := sq ((j:Rat)-10)
  have a : 60≤3*(j:Rat)+K/j := by
    have := Rat.div_mul_cancel (a:=K) (b:=(j:Rat)) (by grind)
    apply Rat.le_of_mul_le_mul_left _ e
    grind
  have :=Rat.intCast_le_intCast.mpr h
  change 98≤costQ 9 P K j
  unfold costQ;simp only [Rat.max_def];grind

theorem unit {P : Int} {u z e : Rat} (g : 38≤P)
    (hu : 13≤u ∧ u≤14) (hz : 0≤z ∧ 4*z≤5) (he : 0≤e ∧ 80*e≤1) :
    19≤bestBill 9 P e u z := by
  let K := u*(27-9*e-3*z)
  have a : 300≤K := by
    have :=nn (show 0≤u-13 by grind) (show 0≤27-9*e-3*z by grind)
    unfold K;grind
  have b : K≤729 := by
    have :=nn (show 0≤u by grind) (show 0≤9*e+3*z by grind)
    unfold K;grind
  have i:=value g a b
  have :=nn he.1 (show 0≤14-u by grind)
  have :=nn he.1 (show 0≤5-4*z by grind)
  unfold bestBill
  dsimp only
  unfold K at i;grind

theorem budgetFloor (hr : 80≤r) (low' : 13*r≤A+B) (high : 2*(A+B)≤27*r-10)
    (thin : 4*B≤5*r) (d : 2*A+B≤27*r-63) (b : 1≤B) :
    19≤Bridge.budget 9 r A B (Bridge.gate r A B) := by
  have t :=Harbor.scaling (show 16≤r by omega)
  have a:=Rat.le_of_lt t.1
  have h : 38≤Bridge.gate r A B := by unfold Bridge.gate;omega
  apply unit h
  · have := Rat.mul_le_mul_of_nonneg_left
      (Rat.intCast_le_intCast.mpr (show 13*r≤3*9*r-9+1-A-B by omega)) a
    have := Rat.mul_le_mul_of_nonneg_left
      (Rat.intCast_le_intCast.mpr (show 3*9*r-9+1-A-B≤14*r by omega)) a
    unfold Harbor.X;grind
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr thin) a
    have := nn (Rat.intCast_le_intCast.mpr (show 0≤B by omega)) a
    unfold Harbor.X;grind
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr hr) a
  grind
end E612.Basin
