import CantBook
namespace E612.Cant
open Large Pairing Oblique Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Price} {v M : Int}

theorem ramp1 (hr : 288≤r) (pay : viable r P) (a1 : quiet r P) (h : 14≤b ∧ b=14 ∧ 1530144*(book P b-0*r)≤3000000*(695520*b-0*r-556416)) :
    ∃ d : Int, 14≤d ∧ 9*d≤5*((1)*r-8) ∧ 1530144*(book P d-1000*r)≤3000000*(765072*d-38640*r+1282848) := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<22) (by decide : (0:Int)<9)
    (show 9*b≤5*(1*r-8) by omega)
  have t : Row r b d 22 5 14 := by
    constructor
    all_goals first | omega | (intro a j i e w m v;constructor <;> omega)
  have :=band pay a1 t l w
  exact ⟨d,by omega⟩

theorem ramp2 (hr : 288≤r) (pay : viable r P) (a1 : quiet r P) (h : 14≤b ∧ 9*b≤5*((1)*r-8) ∧ 1530144*(book P b-1000*r)≤3000000*(765072*b-38640*r+1282848)) :
    ∃ d : Int, 14≤d ∧ 10*d≤5*((3)*r-9) ∧ 1530144*(book P d-2000*r)≤3000000*(834624*d-142968*r+3265080) := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<24) (by decide : (0:Int)<10)
    (show 10*b≤5*(3*r-9) by omega)
  have t : Row r b d 24 5 15 := by
    constructor
    all_goals first | omega | (intro a j i e w m v;constructor <;> omega)
  have :=band pay a1 t l w
  exact ⟨d,by omega⟩

theorem ramp3 (hr : 288≤r) (pay : viable r P) (a1 : quiet r P) (h : 14≤b ∧ 10*b≤5*((3)*r-9) ∧ 1530144*(book P b-2000*r)≤3000000*(834624*b-142968*r+3265080)) :
    ∃ d : Int, 14≤d ∧ 8*d≤7*((3)*r-11) ∧ 1530144*(book P d-3000*r)≤3000000*(892584*d-295113*r+5098065) := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<22) (by decide : (0:Int)<8)
    (show 8*b≤7*(3*r-11) by omega)
  have t : Row r b d 22 7 15 := by
    constructor
    all_goals first | omega | (intro a j i e w m v;constructor <;> omega)
  have :=band pay a1 t l w
  exact ⟨d,by omega⟩

theorem ramp4 (hr : 288≤r) (pay : viable r P) (a1 : quiet r P) (h : 14≤b ∧ 8*b≤7*((3)*r-11) ∧ 1530144*(book P b-3000*r)≤3000000*(892584*b-295113*r+5098065)) :
    ∃ d : Int, 14≤d ∧ 9*d≤7*((5)*r-12) ∧ 1530144*(book P d-4000*r)≤3000000*(931392*d-446033*r+6391665) := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<24) (by decide : (0:Int)<9)
    (show 9*b≤7*(5*r-12) by omega)
  have t : Row r b d 24 7 16 := by
    constructor
    all_goals first | omega | (intro a j i e w m v;constructor <;> omega)
  have :=band pay a1 t l w
  exact ⟨d,by omega⟩

theorem ramp5 (hr : 288≤r) (pay : viable r P) (a1 : quiet r P) (h : 14≤b ∧ 9*b≤7*((5)*r-12) ∧ 1530144*(book P b-4000*r)≤3000000*(931392*b-446033*r+6391665)) :
    ∃ d : Int, 14≤d ∧ 8*d≤8*((5)*r-13) ∧ 1530144*(book P d-5000*r)≤3000000*(973728*d-657713*r+7915761) := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<23) (by decide : (0:Int)<8)
    (show 8*b≤8*(5*r-13) by omega)
  have t : Row r b d 23 8 16 := by
    constructor
    all_goals first | omega | (intro a j i e w m v;constructor <;> omega)
  have :=band pay a1 t l w
  exact ⟨d,by omega⟩

theorem ramp6 (hr : 288≤r) (pay : viable r P) (a1 : quiet r P) (h : 14≤b ∧ 8*b≤8*((5)*r-13) ∧ 1530144*(book P b-5000*r)≤3000000*(973728*b-657713*r+7915761)) :
    ∃ d : Int, 14≤d ∧ 7*d≤9*((5)*r-14) ∧ 1530144*(book P d-6000*r)≤3000000*(1020096*d-955793*r+9770481) := by
  obtain ⟨d,x,l,w,k,f⟩:=reach (by decide : (0:Int)<22) (by decide : (0:Int)<7)
    (show 7*b≤9*(5*r-14) by omega)
  have t : Row r b d 22 9 16 := by
    constructor
    all_goals first | omega | (intro a j i e w m v;constructor <;> omega)
  have :=band pay a1 t l w
  exact ⟨d,by omega⟩

end E612.Cant
