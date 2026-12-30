import HarborCycle
import HalfCore
namespace E612.Sorrel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open Harbor
open E612.Cycle
open scoped Classical
variable {T : Int} {a u : Harbor.Seq} {n : Nat} {saving : Nat → Rat}

def Valid (T r : Int) (a u : Harbor.Seq) (φ : Price) (saving : Nat → Rat) :=
  ∀ i, mark T r a i → mark T r a (i+3) →
    φ (a (i+1)) (a i)-φ (a (i+4)) (a (i+3))+saving i≤
      (cost T r (u (i+1)) (u (i+2)) (u (i+3)):Rat)

noncomputable def bonus (T r : Int) (a u : Harbor.Seq) (φ : Price) (saving : Nat → Rat) (i : Nat) :=
  if mark T r a i then
    if mark T r a (i+3) then saving i else reserve T r (a i) (a (i+1))-φ (a (i+1)) (a i)
  else if mark T r a (i+3) then reserve T r (a (i+4)) (a (i+3))+φ (a (i+4)) (a (i+3))
  else 0

theorem both (a : x+y+z=3*T*r-T+q) (hr : 16≤r) :
    rate r*(cost T r p q w:Rat)=U r x p+U r y q+U r z w := by
  have h := congrArg (fun i : Int => (i:Rat)*eps r) a
  have b := (scaling hr).2.1
  have := congrArg (fun t => t*eps r) h
  have := congrArg (fun t => t*((p:Rat)+q+w-3*T)) b
  have := congrArg (fun t => t*((p:Rat)+q+w-3*T)*eps r) b
  have := congrArg (fun n => n*(T:Rat)) b
  have := congrArg (fun n => n*(T:Rat)*eps r) b
  unfold U X
  unfold cost rate at *
  grind
theorem distribute {φ : Price} (s : Word T r a u) (h : Valid T r a u φ saving) (n : Nat) :
    lev φ T r a n-lev φ T r a (n+3)+rate r*bonus T r a u φ saving n ≤ left T r a u n+near T r a u n+distant T r a u n+right T r a u n := by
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
    · have v := both (T:=T) (r:=r) (x:=a (n+1)) (y:=a (n+2)) (z:=a (n+3))
        (p:=u (n+1)) (q:=u (n+2)) (w:=u (n+3)) b s.hr
      have t0 := Rat.mul_le_mul_of_nonneg_left (h n l f) (scaling s.hr).2.2
      simp only [bonus,lev,left,right,near,distant,ite_eq_left l,ite_eq_left f,E,Harbor.edge]
      unfold V
      grind
    have u0 : Window T r (a (n+4)) (a (n+3)) (a (n+2)) (a (n+1)) (a n)
        (u (n+3)) (u (n+2)) (u (n+1)) := by
      refine ⟨s.ht,s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu (n+2),s.hu (n+1),s.hu n,
        by omega,by omega,by omega,k',by grind,?_,?_⟩
      all_goals unfold mark lit at l f; unfold lit; simp only [Nat.add_assoc,Nat.reduceAdd] at f; omega
    have v := spare u0
    simp only [bonus,lev,left,right,near,distant,ite_eq_left l,ite_eq_right f,E,Harbor.edge]
    unfold single Harbor.edge at v
    unfold V
    grind
  by_cases f : mark T r a (n+3)
  · have u0 : Window T r (a n) (a (n+1)) (a (n+2)) (a (n+3)) (a (n+4))
        (u (n+1)) (u (n+2)) (u (n+3)) :=
      ⟨s.ht,s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu n,s.hu (n+1),s.hu (n+2),
        b,by omega,by omega,j,by grind,f,l⟩
    have v := spare u0
    simp only [bonus,lev,left,right,near,distant,ite_eq_right l,ite_eq_left f,E,Harbor.edge]
    unfold single Harbor.edge at v
    unfold V
    grind
  simp only [bonus,lev,left,right,near,distant,ite_eq_right l,ite_eq_right f]
  grind

theorem globalSum {φ : Price} (s : Word T r a u) (h : Valid T r a u φ saving) (d : Period n a) (c : Period n u) :
    rate r*sum n (bonus T r a u φ saving)≤sum n (E T r a u) := by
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
  have payAll := le n (distribute s h)
  have useAll := le n (allocation s)
  rw [add,sub,rotate vp 3,mul,add,add,add] at payAll
  rw [add,add,add,rotate lp 3,rotate np 2,rotate fp 1,rotate ep 2] at useAll
  grind

theorem universal {φ : Price} (s : Word T r a u) (h : Valid T r a u φ saving)
    (d : Period n a) (c : Period n u) :
    sum n (bonus T r a u φ saving)≤(3*(r:Rat)-1)*(sum n (widths a)-(n:Rat)*T*r) := by
  have v:=globalSum s h d c
  rw [halves s d c,Harbor.identity s d] at v
  obtain ⟨p,j,b⟩:=scaling s.hr
  have e : 0<rate r := by
    have :=Rat.mul_pos (show 0<1+eps r by grind) p
    unfold rate;grind
  have k : rate r*(3*(r:Rat)-1)=2*(1+eps r)*(3-eps r) := by
    unfold rate
    have :=congrArg (· * eps r) j
    grind
  apply Rat.le_of_mul_le_mul_left _ e
  rw [←Rat.mul_assoc,k];exact v
end E612.Sorrel
