import SorrelSpine
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

def scaled (z : Int) : Rat := (z:Rat)/168
theorem walls (hr : 16≤r) (T A B : Int) :
    0≤W T r A B ∧ W T r A B≤8*(r-1)*max 0 (depth T r A B) := by
  have e : 0≤slope T r ∧ slope T r≤8*(r-1) := by unfold slope;split <;> first | omega | split <;> omega
  have l : 0≤max 0 (depth T r A B) := by omega
  have q:=Int.mul_nonneg e.1 l
  have k:=Int.mul_le_mul_of_nonneg_right e.2 l
  unfold W flat
  by_cases b : T=9
  · subst T;rw [ite_eq_left rfl]
    have t : delta r A B≤1953*max 0 (depth 9 r A B) := by unfold delta;omega
    have :=Int.mul_le_mul_of_nonneg_left t (show 0≤r-4 by omega)
    have :=Int.mul_nonneg (show 0≤127*r+5732 by omega) l
    have m : (r-4)*delta r A B≤260*(8*(r-1)*max 0 (depth 9 r A B)) := by grind
    omega
  rw [ite_eq_right b];omega

theorem cap (ht : T=8 ∨ T=9) (hr : 16≤r) (A B : Int) :
    0≤scaled (W T r A B) ∧ scaled (W T r A B)≤reserve T r A B := by
  have q:=Rat.intCast_le_intCast.mpr (walls hr T A B).1
  have k:=Rat.intCast_le_intCast.mpr (walls hr T A B).2
  have o : 0≤max 0 ((B:Rat)/r-2) := by grind
  have a : ((max 0 (depth T r A B):Int):Rat)≤2*max 0 (margin T r A B) := by
    by_cases b : depth T r A B≤0
    · rw [show max 0 (depth T r A B)=0 by omega];grind
    rw [show max 0 (depth T r A B)=depth T r A B by omega]
    unfold depth margin cut
    rcases ht with h|h <;> subst T <;> simp <;> grind
  have v:=Rat.mul_le_mul_of_nonneg_left a (show 0≤(r:Rat)-1 by have :=Rat.intCast_le_intCast.mpr hr;grind)
  have j:=Rat.mul_nonneg (show 0≤(r:Rat)-1 by have :=Rat.intCast_le_intCast.mpr hr;grind)
    (show 0≤max 0 (margin T r A B) by grind)
  unfold scaled reserve;grind

noncomputable def ticket (T r : Int) (n : Nat) (a u : Harbor.Seq) (v : Charge) (i : Nat) :=
  scaled (due T r n a u v i)+scaled (route T r n a u (i+3))-scaled (route T r n a u i)
def empty : Price := fun _ _=>0

theorem valid {v : Charge} (ht : T=8 ∨ T=9) (s : Word T r a u) (pos : 0<n)
    (pa : Period n a) (pu : Period n u) (lim : Allowed T r v) :
    Valid T r a u empty (ticket T r n a u v) := by
  intro i h j
  have :=Rat.intCast_le_intCast.mpr (localStep ht s pos pa pu lim i h j)
  unfold ticket empty scaled;grind

theorem award (ht : T=8 ∨ T=9) (s : Word T r a u) (pos : 0<n)
    (pa : Period n a) (pu : Period n u) (v : Charge) (i : Nat) :
    ticket T r n a u v i≤bonus T r a u empty (ticket T r n a u v) i := by
  by_cases b : doubleCut T r a i
  · unfold bonus;rw [ite_eq_left b.1,ite_eq_left b.2];exact Rat.le_refl
  have c : ¬closed T r a i := fun f=>b ⟨f 0,f 1⟩
  have g : ¬Ahead T r a u i := fun f=>b ((recurrence T r a u i).mp f).1
  have l : ¬Past T r n a u (i+3) := fun f=>b ((past pos pa pu i).mp f).1
  have eq : a (i+3+1)=a (i+4) := rfl
  by_cases h : mark T r a i
  · have j : ¬mark T r a (i+3) :=fun k=>b ⟨h,k⟩
    have k:=cap ht s.hr (a i) (a (i+1))
    have e:=cap ht s.hr (a (i+1)) (a i)
    simp only [ticket,due,interior,bonus,route,ringStep T r pos pa i,c,h,j,g,empty,
      not_true_eq_false,not_false_eq_true,true_and,false_and,↓reduceIte]
    unfold scaled at *;split <;> grind
  have e:=cap ht s.hr (a (i+4)) (a (i+3))
  by_cases j : mark T r a (i+3) <;>
    simp only [ticket,due,interior,bonus,route,ringStep T r pos pa i,c,h,j,g,l,empty,eq,
      not_true_eq_false,not_false_eq_true,true_and,false_and,↓reduceIte] <;>
    unfold scaled at * <;> grind
end E612.Sorrel
