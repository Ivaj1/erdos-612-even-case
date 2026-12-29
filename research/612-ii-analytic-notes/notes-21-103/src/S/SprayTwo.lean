import SprayOne
namespace E612.Spray
open Endpoint Harbor Inlet
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R i j k T p q w A D : Int}

variable {f : Price} {a u : Harbor.Seq} {n : Nat}

def top (T r A B : Int) := max (Water.top T r A B) (supply T r A B)
def ceiling (T r : Int) (f : Price) : Prop :=
  ∀ A B, 1≤A → 1≤B → lit T r A B → -top T r A B≤f A B ∧ f A B≤top T r B A

theorem together (a : Window T r L x y z R p q w) :
    rate r*top T r R z≤single T r x y z p q w := by
  have := Water.together a;have := liquid a
  unfold top;simp only [Rat.max_def];grind

theorem enter (b : ceiling T r f) (a : Window T r L x y z R p q w) :
    -(V f r R z)≤single T r x y z p q w := by
  have t := (b R z a.hR a.hz a.mark).1
  have := Rat.mul_le_mul_of_nonneg_left t (scaling a.hr).2.2
  have := together a
  unfold V; grind

theorem depart (b : ceiling T r f) (a : Window T r R z y x L w q p) :
    V f r x L≤single T r z y x w q p := by
  have h : lit T r x L := by have := a.mark; unfold lit at *; omega
  have t := (b x L a.hz a.hR h).2
  have := Rat.mul_le_mul_of_nonneg_left t (scaling a.hr).2.2
  have := together a
  unfold V; grind


def Valid (T r : Int) (a u : Seq) (f : Price) : Prop :=
  ceiling T r f ∧ ∀ i, mark T r a i → mark T r a (i+3) →
    f (a (i+1)) (a i) - f (a (i+4)) (a (i+3)) ≤ (cost T r (u (i+1)) (u (i+2)) (u (i+3)):Rat)



theorem route {φ : Price} (s : Word T r a u) (h : Valid T r a u φ) (n : Nat) :
    lev φ T r a n-lev φ T r a (n+3) ≤ left T r a u n+near T r a u n+distant T r a u n+right T r a u n := by
  have t := s.triple n
  have b := s.triple (n+1)
  have c := s.triple (n+2)
  have j := pair s n
  have k := pair s (n+1)
  have j' : u (n+1)*a (n+2)+u (n+2)*a (n+1)≤2*r*u (n+2)*u (n+1) := by grind
  have k' : u (n+2)*a (n+3)+u (n+3)*a (n+2)≤2*r*u (n+3)*u (n+2) := by grind
  have e1 := mass t s.hr (s.hu n)
  have e2 := mass b s.hr (s.hu (n+1))
  have e3 := mass c s.hr (s.hu (n+2))
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c e2 e3 k
  by_cases l : mark T r a n
  · by_cases f : mark T r a (n+3)
    · have v := double (f:=φ) (r:=r) (L:=a n) (x:=a (n+1)) (y:=a (n+2)) (z:=a (n+3))
        (R:=a (n+4)) (p:=u (n+1)) (q:=u (n+2)) (w:=u (n+3))
        b s.hr (h.2 n l f)
      simp only [lev,left,right,near,distant,ite_eq_left l,ite_eq_left f,E,edge]
      grind
    have u0 : Window T r (a (n+4)) (a (n+3)) (a (n+2)) (a (n+1)) (a n)
        (u (n+3)) (u (n+2)) (u (n+1)) := by
      refine ⟨s.ht,s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu (n+2),s.hu (n+1),s.hu n,
        by omega,by omega,by omega,k',by grind,?_,?_⟩
      all_goals unfold mark lit at l f; unfold lit; simp only [Nat.add_assoc,Nat.reduceAdd] at f; omega
    have v := depart h.1 u0
    simp only [lev,left,right,near,distant,ite_eq_left l,ite_eq_right f,E,edge]
    unfold single edge at v
    grind
  by_cases f : mark T r a (n+3)
  · have u0 : Window T r (a n) (a (n+1)) (a (n+2)) (a (n+3)) (a (n+4))
        (u (n+1)) (u (n+2)) (u (n+3)) :=
      ⟨s.ht,s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu n,s.hu (n+1),s.hu (n+2),
        b,by omega,by omega,j,by grind,f,l⟩
    have v := enter h.1 u0
    simp only [lev,left,right,near,distant,ite_eq_right l,ite_eq_left f,E,edge]
    unfold single edge at v
    grind
  simp only [lev,left,right,near,distant,ite_eq_right l,ite_eq_right f]
  grind


open E612.Cycle
theorem allPaid {φ : Price} (s : Word T r a u) (h : Valid T r a u φ) (d : Period n a) (c : Period n u) :
    0≤sum n (E T r a u) := by
  have d' (i k : Nat) : a (i+n+k)=a (i+k) := by rw [show i+n+k=i+k+n by omega,d]
  have c' (i k : Nat) : u (i+n+k)=u (i+k) := by rw [show i+n+k=i+k+n by omega,c]
  have m : Period n (mark T r a) := by intro i; unfold mark; rw [d',d]
  have m' (i k : Nat) : mark T r a (i+n+k)=mark T r a (i+k) := by rw [show i+n+k=i+k+n by omega,m]
  have ep : Period n (E T r a u) := by intro i; unfold E; rw [d',c',d',c']
  have ep' (i k : Nat) : E T r a u (i+n+k)=E T r a u (i+k) := by rw [show i+n+k=i+k+n by omega,ep]
  have lp : Period n (left T r a u) := by
    intro i; unfold left; simp only [d',c',d i]; have := m i; grind
  have vp : Period n (lev φ T r a) := by intro i; unfold lev; simp only [d',d i]; have := m i; grind
  have np : Period n (near T r a u) := by intro i; unfold near; simp only [ep i]; have := m i; have := m' i 3; grind
  have fp : Period n (distant T r a u) := by intro i; unfold distant; simp only [ep']; have := m i; have := m' i 3; grind
  have payAll := le n (route s h)
  have useAll := le n (allocation s)
  rw [sub,rotate vp 3,add,add,add] at payAll
  rw [add,add,add,rotate lp 3,rotate np 2,rotate fp 1,rotate ep 2] at useAll
  grind


theorem fromNew {φ : Price} (s : Word T r a u) (h : Valid T r a u φ) (d : Period n a) (c : Period n u) :
    (n:Rat)*T*r≤sum n (widths a) := by
  have h0 := allPaid s h d c
  rw [halves s d c,Harbor.identity s d] at h0
  obtain ⟨e,k,_⟩ := scaling s.hr
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr s.hr) (Rat.le_of_lt e)
  have p := Rat.mul_pos (show 0<2*(1+eps r) by grind) (show 0<3-eps r by grind)
  have := Rat.le_of_mul_le_mul_left (a:=0) (b:=sum n (widths a)-(n:Rat)*T*r)
    (by grind) p
  grind



end E612.Spray
