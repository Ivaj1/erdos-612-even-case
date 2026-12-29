import CantSteps
namespace E612.Cant
open Large Pairing Oblique Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Price} {v M : Int}

theorem junction (hr : 288≤r) (pay : viable r P) (a1 : quiet r P)
    (h : 14≤b ∧ 7*b≤9*(5*r-14) ∧
        1530144*(book P b-6000*r)≤3000000*(1020096*b-955793*r+9770481)) :
    False := by
  obtain ⟨d,x,y,n,x0,x1,y0,a,u,v,e⟩:=fill (by omega : 120≤r) h.1 h.2.1
  have t : Row r b (b+18*x) 18 11 15 := by
    constructor
    all_goals first | omega | (intro a j i e w m v;constructor <;> omega)
  have t' : Row r (b+18*x) d 21 10 16 := by
    constructor
    all_goals first | omega | (intro a j i e w m v;constructor <;> omega)
  have f:=band pay a1 t x0 rfl
  have f':=band pay a1 t' y0 a
  have cost : 1530144*(book P d-8000*r)≤3000000*(1020096*d-955793*r+9770481) := by omega
  have q:=lower pay (by omega : 120≤r) (by omega : 14≤d) v e
  unfold book at cost;omega

theorem variation (hr : 288≤r) (pay : viable r P) :
    ∃ L d : Int, 1≤L ∧ 144*(L-1)≤10*r ∧ 14≤d ∧ d+2*L≤8*r+2 ∧
      1000*r<3*(H P L d-H P 1 d) := by
  apply Classical.byContradiction
  intro reject
  have a1 : quiet r P := by
    intro L d x y z u
    by_cases v : 1000*r<3*(H P L d-H P 1 d)
    · exact False.elim (reject ⟨L,d,x,y,z,u,v⟩)
    omega
  have :=fourteen (by omega : 120≤r) pay
  obtain ⟨_,v1⟩:=ramp1 (b:=14) hr pay a1 (by unfold book;omega)
  obtain ⟨_,v2⟩:=ramp2 hr pay a1 v1
  obtain ⟨_,v3⟩:=ramp3 hr pay a1 v2
  obtain ⟨_,v4⟩:=ramp4 hr pay a1 v3
  obtain ⟨_,v5⟩:=ramp5 hr pay a1 v4
  obtain ⟨_,v6⟩:=ramp6 hr pay a1 v5
  exact junction hr pay a1 v6
end E612.Cant
