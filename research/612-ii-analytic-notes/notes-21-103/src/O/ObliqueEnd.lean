import ObliqueLadder
namespace E612.Oblique
open Large Pairing Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

theorem fill (hr : 120≤r) (g : 14≤b) (l : 7*b≤9*(5*r-14)) :
    ∃ (d x y : Int) (n : Nat), 0≤x ∧ x≤6 ∧ 0≤y ∧ d=b+18*x+21*y ∧
      8*r-38≤d ∧ d≤8*r ∧ 13*(n:Int)+2*d+11=27*r := by
  let v:=(8*r-b)/3
  let f:=v-(v-11*(r-11-2*b))%13
  let x:=(-f)%7
  let y:=(f-6*x)/7
  let d:=b+3*f
  have t : 8*r-38≤d ∧ d≤8*r := by unfold d f v;omega
  have e : f=6*x+7*y := by unfold y x;omega
  have z : 13*((27*r-11-2*d)/13)+2*d+11=27*r := by unfold d f;omega
  refine ⟨d,x,y,((27*r-11-2*d)/13).toNat,?_⟩
  have :=show 0≤x ∧ x≤6 by unfold x;omega
  unfold d at *;omega

theorem finish {P : Int → Int} (hr : 120≤r) (g : permitted r P)
    (h : 14≤b ∧ 7*b≤9*(5*r-14) ∧ 1530144*spread P b≤1020096*b-955793*r+9770481) :
    False := by
  obtain ⟨d,x,y,n,x0,x1,y0,a,u,v,e⟩:=fill hr h.1 h.2.1
  have t : ∀ j, b+18≤j → j≤b+18*x → spread P j≤spread P (j-18)+12 := by
    intro j i l
    exact single g (show Axis r j 11 15 by constructor <;> omega)
  have f:=repeatStep g (by decide : (0:Int)<18) t x0 rfl
  have t' : ∀ j, b+18*x+21≤j → j≤d → spread P j≤spread P (j-21)+14 := by
    intro j i l
    exact single g (show Axis r j 10 16 by constructor <;> omega)
  have f':=repeatStep g (by decide : (0:Int)<21) t' y0 a
  have cost : 1530144*spread P d≤1020096*d-955793*r+9770481 := by omega
  have q:=g _ _ _ (link hr (by omega : 14≤d) v e)
  unfold spread at cost;omega

theorem impossible (hr : 120≤r) (P : Int → Int) : ¬permitted r P := by
  intro g
  have :=start hr g
  obtain ⟨_,v1⟩:=level1 (b:=14) hr g (by omega)
  obtain ⟨_,v2⟩:=level2 hr g v1
  obtain ⟨_,v3⟩:=level3 hr g v2
  obtain ⟨_,v4⟩:=level4 hr g v3
  obtain ⟨_,v5⟩:=level5 hr g v4
  obtain ⟨_,v6⟩:=level6 hr g v5
  exact finish hr g v6
end E612.Oblique
