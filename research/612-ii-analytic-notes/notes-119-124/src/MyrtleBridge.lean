import MyrtleValid
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open Harbor
open E612.Cycle
open scoped Classical
variable {a u : Harbor.Seq} {n : Nat}

theorem spareExtra (hr : 200≤r) (A B : Int) :
    (extra r A B:Rat)/277200000≤Harbor.reserve 8 r A B+value r A B := by
  have b:=(band hr A B).2.2
  have k:=Rat.intCast_le_intCast.mpr (Int.le_trans b (upper hr A B))
  have l : ((max 0 (depth r A B) : Int) : Rat)≤2*max 0 (margin 8 r A B) := by
    unfold margin cut depth
    simp only [show (8:Int)≠7 by decide, ↓reduceIte]
    have p : 0≤max 0 ((B:Rat)/r-2) := by grind
    by_cases a : (0:Int)≤24*r-28-2*(A+B)
    · rw [show max 0 (24*r-28-2*(A+B))=24*r-28-2*(A+B) by omega]
      grind
    rw [show max 0 (24*r-28-2*(A+B))=0 by omega]
    grind
  have e:=Rat.mul_le_mul_of_nonneg_left l
    (show 0≤(r:Rat)-1 by have :=Rat.intCast_le_intCast.mpr hr;grind)
  unfold value Harbor.reserve;grind

variable {i' : Nat}
theorem frontExtra (hr : 200≤r) (h : mark 8 r a i') (u : Harbor.Seq) :
    drift r a u i'≤Harbor.reserve 8 r (a (i'+1)) (a i')+value r (a (i'+1)) (a i') := by
  have h1:=spareExtra hr (a (i'+1)) (a i')
  have h2:=rational hr (a (i'+1)) (a i')
  have :=Rat.intCast_le_intCast.mpr (band hr (a i') (a (i'+1))).1
  unfold drift;rw [ite_eq_left h]; split <;> grind

theorem backExtra (hr : 200≤r) (h : mark 8 r a i') (u : Harbor.Seq) :
    -drift r a u i'≤Harbor.reserve 8 r (a i') (a (i'+1))-value r (a (i'+1)) (a i') := by
  have h1:=spareExtra hr (a i') (a (i'+1))
  have h2:=rational hr (a i') (a (i'+1))
  have :=Rat.intCast_le_intCast.mpr (band hr (a (i'+1)) (a i')).1
  unfold drift value;unfold value at h1 h2
  rw [ite_eq_left h,flip hr (a (i'+1)) (a i')];split <;> grind

theorem coveredSum (hr : 200≤r) (a u : Harbor.Seq) (i : Nat) :
    bonus8 r a u i≤bonus 8 r a u (value r) (bonus8 r a u) i := by
  by_cases b : doubleCut r a i
  · unfold bonus;rw [ite_eq_left b.1,ite_eq_left b.2]
    exact Rat.le_refl
  have h0 : ¬Ahead r a u i := fun h=>b ((recurrence r a u i).mp h).1
  have y : score r a u i=0 := by
    simp [score,flag,turn,risky,b,h0];grind
  unfold bonus8
  rw [y]
  by_cases h : mark 8 r a i
  · have j : ¬mark 8 r a (i+3) := fun g=>b ⟨h,g⟩
    have z : drift r a u (i+3)=0 := by unfold drift;rw [ite_eq_right j]
    unfold bonus
    rw [ite_eq_left h,ite_eq_right j,z]
    have :=backExtra hr h u;grind
  have z : drift r a u i=0 := by unfold drift;rw [ite_eq_right h]
  unfold bonus;rw [ite_eq_right h,z]
  by_cases j : mark 8 r a (i+3)
  · rw [ite_eq_left j]
    have :=frontExtra hr j u;grind
  have w : drift r a u (i+3)=0 := by unfold drift;rw [ite_eq_right j]
  rw [ite_eq_right j,w];grind
end E612.Myrtle
