import ElmLift
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

theorem liftJoin (hr : 5≤r) (s : Join r t h A B u w v f) :
    Join r (nextT r t) h (A+3*(3*r-1)) (B+3*(3*r-1)) (u+(3*r-1)) (w+(3*r-1))
      (v+(7*r-2)) (f+(7*r-2)) := by
  have zz := Int.mul_nonneg (show 0≤r by omega) (show 0≤r-5 by omega)
  have e : 3*(3*r-1)≤2*inc r := by unfold inc;grind
  have e1 : 0≤(4*r-4)*(3*r-1) := Int.mul_nonneg (by omega) (by omega)
  have e2 : (4*r-4)*(3*r-1)≤2*inc r := by unfold inc;grind
  have e3 : (4*r-4)*(3*r-1)≤(2*r-3)*(7*r-2) := by grind
  refine ⟨keep hr s.h0,?_,?_,?_,?_,?_,?_,s.room,s.high,?_⟩
  · apply boost s.left rfl rfl (by omega) e <;> omega
  · apply boost s.rear rfl rfl (by omega) e <;> omega
  · apply boost (V:=7*r-2) s.big _ rfl e1 e2 (by omega) e3
    unfold nextT;grind
  · apply boost (V:=7*r-2) s.wide _ rfl e1 e2 (by omega) e3
    unfold nextT;grind
  · apply boost (U:=4*r-1) (V:=2*r) s.front <;> omega
  · apply boost (U:=4*r-1) (V:=2*r) s.last <;> omega
  · have :=s.pay
    unfold nextT
    omega

inductive Spine (r t : Int) : Int → Int → Int → Int → Prop where
| core {A B h : Int} : bound r t h 1 h → A+B+h=t*(3*r-1)+1 → Spine r t A B h 0
| wrap {A B h m j p : Int} : Step r t A B h j (r+m+1) p →
    Spine r t (A+p-1) (B+p-1) j m → Spine r t A B h (m+1)

theorem Spine.len (s : Spine r t A B h m) : 0≤m := by
  induction s <;> omega

theorem Spine.real (s : Spine r t A B h m) : Via r t A B h m := by
  induction s with
  | core g e => exact center g e
  | wrap g _ e => exact extend g e

theorem Spine.lift (hr : 5≤r) (s : Spine r t A B h m) (hb : m≤r-2) :
    Spine r (nextT r t) (A+delta r m) (B+delta r m) h m := by
  induction s with
  | core g e =>
    apply Spine.core (keep hr g)
    unfold nextT delta;grind
  | @wrap A B h m j p g f ih =>
    apply Spine.wrap (liftStep hr f.len hb g)
    have e (x : Int) : x+delta r (m+1)+(p+2*(3*r-1))-1=x+p-1+delta r m := by
      unfold delta;grind
    rw [e,e]; exact ih (by omega)

def Seed (r t : Int) := ∃ h A B u w v f, Join r t h A B u w v f ∧ Spine r t A B h (r-2)

theorem Seed.unit (s : Seed r t) : UnitWord r t := by
  obtain ⟨_,_,_,_,_,_,_,g,e⟩:=s
  exact finish g e.real

theorem Seed.lift (hr : 5≤r) (s : Seed r t) : Seed r (nextT r t) := by
  obtain ⟨_,_,_,_,_,_,_,g,e⟩:=s
  have v:=e.lift hr (Int.le_refl _)
  rw [show delta r (r-2)=3*(3*r-1) by unfold delta;grind] at v
  exact ⟨_,_,_,_,_,_,_,liftJoin hr g,v⟩

theorem repeatSeed (hr : 5≤r) (s : Seed r t) (n : Nat) :
    UnitWord r (t+(4*r-2)*n) := by
  suffices h : Seed r (t+(4*r-2)*n) from h.unit
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [show t+(4*r-2)*((n.succ : Nat):Int)=nextT r (t+(4*r-2)*n) by
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one];unfold nextT;omega]
    exact ih.lift hr

theorem plant (g : valid r t h x) (c : Spine r t (x/2) (x-x/2) h m) (n : m=r-2) :
    Seed r t := by
  rw [n] at c
  unfold valid at g
  exact ⟨_,_,_,_,_,_,_,g,c⟩
end E612.Elm
