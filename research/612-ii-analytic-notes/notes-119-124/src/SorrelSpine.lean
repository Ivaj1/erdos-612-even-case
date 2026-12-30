import SorrelAngular
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

abbrev Charge := Int → Int → Int
def Allowed (T r : Int) (v : Charge) :=
  ∀{L x y z R p q w}, Gate T r L x y z R p q w →
   excess T p q w≤threshold r → v x L≤margin0 T r x L

noncomputable def route (T r : Int) (n : Nat) (a u : Harbor.Seq) (i : Nat) :=
  let A:=a (i+1)
  let B:=a i
  if closed T r a i then fixed r A B
  else if ¬mark T r a i then 0
  else if ¬Past T r n a u i then W T r A B
  else if ¬Ahead T r a u i then -W T r B A
  else base A B

def interior (T r : Int) (n : Nat) (a u : Harbor.Seq) (i : Nat) :=
  ¬closed T r a i ∧ Ahead T r a u i ∧ Past T r n a u (i+3)

noncomputable def due (T r : Int) (n : Nat) (a u : Harbor.Seq) (v : Charge) (i : Nat) : Int :=
  if interior T r n a u i then
    56*(3*r-1)*excess T (u (i+1)) (u (i+2)) (u (i+3))+
      (if Past T r n a u i then 0 else v (a (i+1)) (a i))+
      (if Ahead T r a u (i+3) then 0 else v (a (i+3)) (a (i+4)))
  else 0

theorem routePer (T r : Int) (pa : Period n a) (pu : Period n u) :
    Period n (route T r n a u) := by
  intro i
  have m : mark T r a (i+n)=mark T r a i := by
    unfold mark;rw [show i+n+1=i+1+n by omega,pa,pa]
  simp only [route,ring T r pa i,m,repeatPast T r n a u i,repeatAhead T r pa pu i,
    show i+n+1=i+1+n by omega,pa i,pa (i+1)]

theorem localStep {v : Charge} (ht : T=8 ∨ T=9) (s : Word T r a u) (pos : 0<n)
    (pa : Period n a) (pu : Period n u) (lim : Allowed T r v)
    (i : Nat) (h : mark T r a i) (j : mark T r a (i+3)) :
    route T r n a u (i+3)-route T r n a u i+due T r n a u v i≤
      168*cost T r (u (i+1)) (u (i+2)) (u (i+3)) := by
  have g:=takeGate ht s i h j
  have eq : a (i+3+1)=a (i+4):=rfl
  by_cases cl : closed T r a i
  · simpa only [route,due,interior,ringStep T r pos pa i,cl,eq,not_true_eq_false,false_and,↓reduceIte,
        Int.add_zero] using full g
  have b : doubleCut T r a i:=⟨h,j⟩
  have e:=past (T:=T) (r:=r) pos pa pu i
  have d:=recurrence T r a u i
  have z:=zero g
  simp only [route,due,interior,ringStep T r pos pa i,cl,eq,h,j,not_true_eq_false,not_false_eq_true,true_and,↓reduceIte]
  by_cases l : low T r u i
  · have f : Ahead T r a u i :=d.mpr ⟨b,.inl l⟩
    have p : Past T r n a u (i+3) :=e.mpr ⟨b,.inl l⟩
    have k:=lim g (by unfold low at l;unfold excess;omega)
    have m:=lim g.rev (by unfold low at l;unfold excess;omega)
    simp only [f,p,not_true_eq_false,true_and,↓reduceIte]
    unfold margin0 base at k m;unfold base at *
    by_cases u1 : Past T r n a u i <;> by_cases u2 : Ahead T r a u (i+3) <;>
      simp only [u1,u2,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> omega
  have y : Ahead T r a u i=Ahead T r a u (i+3) := by apply propext;simpa only [b,l,true_and,false_or] using d
  have t : Past T r n a u (i+3)=Past T r n a u i := by apply propext;simpa only [b,l,true_and,false_or] using e
  have k:=shield g (by unfold low at l;unfold excess;omega)
  have m:=shield g.rev (by unfold low at l;unfold excess;omega)
  unfold cost at m k ⊢
  rw [show u (i+3)+u (i+2)+u (i+1)=u (i+1)+u (i+2)+u (i+3) by omega] at m
  unfold cost at z
  by_cases u1 : Past T r n a u i <;> by_cases u2 : Ahead T r a u (i+3) <;>
    simp only [y,t,u1,u2,not_true_eq_false,not_false_eq_true,↓reduceIte,true_and,false_and,and_false] <;> omega
end E612.Sorrel
