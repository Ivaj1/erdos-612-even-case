import SorrelFloor
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

noncomputable def first (T r : Int) (n : Nat) (a u : Harbor.Seq) (i : Nat) : Rat :=
  if interior T r n a u i ∧ ¬Past T r n a u i then 1 else 0
noncomputable def last (T r : Int) (n : Nat) (a u : Harbor.Seq) (i : Nat) : Rat :=
  if interior T r n a u i ∧ ¬Ahead T r a u (i+3) then 1 else 0
noncomputable def live (T r : Int) (n : Nat) (a u : Harbor.Seq) (i : Nat) : Rat :=
  if ¬closed T r a i ∧ Ahead T r a u i ∧ Past T r n a u i then 1 else 0
noncomputable def mass (T r : Int) (n : Nat) (a u : Harbor.Seq) (i : Nat) : Rat :=
  if interior T r n a u i then (excess T (u (i+1)) (u (i+2)) (u (i+3)):Rat) else 0
noncomputable def blocks (T r : Int) (n : Nat) (a u : Harbor.Seq) := sum n (first T r n a u)
noncomputable def net (T r : Int) (n : Nat) (a u : Harbor.Seq) := sum n (mass T r n a u)

theorem continuity (pos : 0<n) (pa : Period n a) (pu : Period n u) (i : Nat) :
    live T r n a u (i+3)-live T r n a u i=first T r n a u i-last T r n a u i := by
  have p:=past (T:=T) (r:=r) pos pa pu i
  have d:=recurrence T r a u i
  unfold live first last interior
  rw [ringStep T r pos pa i]
  grind

theorem counts (T r : Int) (pos : 0<n) (pa : Period n a) (pu : Period n u) :
    sum n (last T r n a u)=blocks T r n a u := by
  have g : Period n (live T r n a u) := by
    intro i;unfold live;rw [ring T r pa i,repeatPast T r n a u i,repeatAhead T r pa pu i]
  have z : sum n (fun i=>live T r n a u (i+3)-live T r n a u i)=
      sum n (fun i=>first T r n a u i-last T r n a u i) := by
    exact congrArg (Cycle.sum n) (funext (continuity pos pa pu))
  rw [sub,sub,rotate g 3] at z
  unfold blocks;grind

theorem expand (T r C : Int) (n : Nat) (a u : Harbor.Seq) (i : Nat) :
    scaled (due T r n a u (fun _ _=>C) i)=
      ((r:Rat)-1/3)*mass T r n a u i+scaled C*first T r n a u i+scaled C*last T r n a u i := by
  unfold scaled due mass first last
  by_cases b : interior T r n a u i <;> simp only [b,true_and,false_and,↓reduceIte]
  · by_cases j : Past T r n a u i <;> by_cases d : Ahead T r a u (i+3) <;>
      simp only [j,d,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> grind
  grind

theorem account (T r C : Int) (pos : 0<n) (pa : Period n a) (pu : Period n u) :
    retained T r n a u (fun _ _=>C)=
      ((r:Rat)-1/3)*net T r n a u+2*scaled C*blocks T r n a u := by
  unfold retained
  rw [funext (expand T r C n a u),add,add,mul,mul,mul,counts T r pos pa pu]
  unfold blocks net;grind
end E612.Sorrel
