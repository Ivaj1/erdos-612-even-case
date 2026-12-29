import ObliqueCharge
namespace E612.Oblique
open Large Pairing Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Int → Int}

theorem level1 (hr : 120≤r) (g : permitted r P) (h : 14≤b ∧ b=14 ∧ 1530144*spread P b≤695520*b-0*r-556416) :
    ∃ d : Int, 14≤d ∧ 9*d≤5*((1)*r-8) ∧ 1530144*spread P d≤765072*d-38640*r+1282848 := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<22) (by decide : (0:Int)<9)
    (show 9*b≤5*(1*r-8) by omega)
  have t : ∀ j, b+22≤j → j≤d → spread P j≤spread P (j-22)+10 := by
    intro j a e
    exact single g (show Axis r j 5 14 by constructor <;> omega)
  have :=repeatStep g (by decide : (0:Int)<22) t l w
  exact ⟨d,by omega⟩

theorem level2 (hr : 120≤r) (g : permitted r P) (h : 14≤b ∧ 9*b≤5*((1)*r-8) ∧ 1530144*spread P b≤765072*b-38640*r+1282848) :
    ∃ d : Int, 14≤d ∧ 10*d≤5*((3)*r-9) ∧ 1530144*spread P d≤834624*d-142968*r+3265080 := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<24) (by decide : (0:Int)<10)
    (show 10*b≤5*(3*r-9) by omega)
  have t : ∀ j, b+24≤j → j≤d → spread P j≤spread P (j-24)+12 := by
    intro j a e
    exact single g (show Axis r j 5 15 by constructor <;> omega)
  have :=repeatStep g (by decide : (0:Int)<24) t l w
  exact ⟨d,by omega⟩

theorem level3 (hr : 120≤r) (g : permitted r P) (h : 14≤b ∧ 10*b≤5*((3)*r-9) ∧ 1530144*spread P b≤834624*b-142968*r+3265080) :
    ∃ d : Int, 14≤d ∧ 8*d≤7*((3)*r-11) ∧ 1530144*spread P d≤892584*d-295113*r+5098065 := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<22) (by decide : (0:Int)<8)
    (show 8*b≤7*(3*r-11) by omega)
  have t : ∀ j, b+22≤j → j≤d → spread P j≤spread P (j-22)+12 := by
    intro j a e
    exact single g (show Axis r j 7 15 by constructor <;> omega)
  have :=repeatStep g (by decide : (0:Int)<22) t l w
  exact ⟨d,by omega⟩

theorem level4 (hr : 120≤r) (g : permitted r P) (h : 14≤b ∧ 8*b≤7*((3)*r-11) ∧ 1530144*spread P b≤892584*b-295113*r+5098065) :
    ∃ d : Int, 14≤d ∧ 9*d≤7*((5)*r-12) ∧ 1530144*spread P d≤931392*d-446033*r+6391665 := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<24) (by decide : (0:Int)<9)
    (show 9*b≤7*(5*r-12) by omega)
  have t : ∀ j, b+24≤j → j≤d → spread P j≤spread P (j-24)+14 := by
    intro j a e
    exact single g (show Axis r j 7 16 by constructor <;> omega)
  have :=repeatStep g (by decide : (0:Int)<24) t l w
  exact ⟨d,by omega⟩

theorem level5 (hr : 120≤r) (g : permitted r P) (h : 14≤b ∧ 9*b≤7*((5)*r-12) ∧ 1530144*spread P b≤931392*b-446033*r+6391665) :
    ∃ d : Int, 14≤d ∧ 8*d≤8*((5)*r-13) ∧ 1530144*spread P d≤973728*d-657713*r+7915761 := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<23) (by decide : (0:Int)<8)
    (show 8*b≤8*(5*r-13) by omega)
  have t : ∀ j, b+23≤j → j≤d → spread P j≤spread P (j-23)+14 := by
    intro j a e
    exact single g (show Axis r j 8 16 by constructor <;> omega)
  have :=repeatStep g (by decide : (0:Int)<23) t l w
  exact ⟨d,by omega⟩

theorem level6 (hr : 120≤r) (g : permitted r P) (h : 14≤b ∧ 8*b≤8*((5)*r-13) ∧ 1530144*spread P b≤973728*b-657713*r+7915761) :
    ∃ d : Int, 14≤d ∧ 7*d≤9*((5)*r-14) ∧ 1530144*spread P d≤1020096*d-955793*r+9770481 := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<22) (by decide : (0:Int)<7)
    (show 7*b≤9*(5*r-14) by omega)
  have t : ∀ j, b+22≤j → j≤d → spread P j≤spread P (j-22)+14 := by
    intro j a e
    exact single g (show Axis r j 9 16 by constructor <;> omega)
  have :=repeatStep g (by decide : (0:Int)<22) t l w
  exact ⟨d,by omega⟩

end E612.Oblique
