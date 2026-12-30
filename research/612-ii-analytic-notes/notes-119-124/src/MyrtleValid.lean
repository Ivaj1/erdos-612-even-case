import MyrtleAhead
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

noncomputable def score (r : Int) (a u : Harbor.Seq) (i : Nat) : Rat :=
  (r:Rat)*(r-4)/198*flag (turn r a u) i-(r:Rat)*flag (risky r a u) i
noncomputable def bonus8 (r : Int) (a u : Harbor.Seq) (i : Nat) : Rat :=
  score r a u i+drift r a u (i+3)-drift r a u i

theorem via (s : Gate r L x y z R p q w) (h : 25≤p+q+w) :
    price r R z-price r x L+max 0 (extra r L x-extra r z R)≤277200000*cost 8 r p q w := by
  have d:=earn s.rev (by omega)
  rw [flip s.hr L x,flip s.hr z R] at d
  unfold cost at *
  rw [show w+q+p=p+q+w by omega] at d
  omega

theorem valid (hr : 200≤r) (s : Harbor.Word 8 r a u) :
    Valid 8 r a u (value r) (bonus8 r a u) := by
  intro i b c
  have l:=raw hr s i b c
  have e : doubleCut r a i := ⟨b,c⟩
  have eq : a (i+3+1)=a (i+4) := rfl
  have vv : 0≤(r:Rat) := by have :=Rat.intCast_le_intCast.mpr hr;grind
  unfold bonus8 score drift flag turn risky
  simp only [ite_eq_left b,ite_eq_left c,eq,e,true_and]
  by_cases f : low u i
  · have pos :=Ahead.now i e f
    unfold low at f
    have w1:=charged l f
    have w2:=charged l.rev (by omega)
    have mx:=Rat.intCast_le_intCast.mpr (band hr (a (i+4)) (a (i+3))).2.1
    have h0 : value r (a (i+1)) (a i)-value r (a (i+4)) (a (i+3))≤
        (cost 8 r (u (i+1)) (u (i+2)) (u (i+3)):Rat)+
        (r:Rat)*(if special r a u i then (1:Rat) else 0) := by
      unfold value
      rcases either l with v|⟨d,v⟩
      · have :=Rat.intCast_le_intCast.mpr v;split <;> grind
      have t : special r a u i :=d
      rw [ite_eq_left t]
      have :=Rat.intCast_le_intCast.mpr v;grind
    simp only [pos, true_and,↓reduceIte,w1,w2]
    by_cases p : Ahead r a u (i+3)
    · simp only [p,not_true_eq_false,↓reduceIte]
      grind
    simp only [p,not_false_eq_true,↓reduceIte]
    unfold room;grind
  have h : Ahead r a u i ↔ Ahead r a u (i+3) := by rw [recurrence r a u i];simp [e,f]
  have z : ¬special r a u i := by unfold special arm;unfold low at f;omega
  have d : 25≤u (i+1)+u (i+2)+u (i+3) := by unfold low at f;omega
  simp only [h,z,and_not_self,↓reduceIte]
  unfold value
  by_cases b0 : Ahead r a u (i+3)
  · have v:=earn l d
    have :=Rat.intCast_le_intCast.mpr (show price r (a (i+4)) (a (i+3))-price r (a (i+1)) (a i)+
        (extra r (a (i+4)) (a (i+3))-extra r (a (i+1)) (a i))
        ≤277200000*cost 8 r (u (i+1)) (u (i+2)) (u (i+3)) by omega)
    simp only [b0,↓reduceIte];grind
  have v:=via l d
  have :=Rat.intCast_le_intCast.mpr (show price r (a (i+4)) (a (i+3))-price r (a (i+1)) (a i)+
      (extra r (a i) (a (i+1))-extra r (a (i+3)) (a (i+4)))
      ≤277200000*cost 8 r (u (i+1)) (u (i+2)) (u (i+3)) by omega)
  simp only [b0,↓reduceIte];grind
end E612.Myrtle
