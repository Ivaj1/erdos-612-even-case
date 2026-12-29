import HarborAccounting
namespace E612.Harbor
open scoped Classical
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
abbrev Seq := Nat → Int
variable {T r L x y z R p q w i j : Int} {a u : Seq}

structure Word (T r : Int) (a u : Seq) : Prop where
  ht : tier T
  hr : 16≤r
  ha : ∀ i, 1≤a i
  hu : ∀ i, 1≤u (i+1)
  triple : ∀ i, a i + a (i+1) + a (i+2) = 3*T*r-T+u (i+1)
  bonds : ∀ i, a i*u (i+1)+a (i+1)*u i≤2*r*u i*u (i+1)
def mark (T r : Int) (a : Seq) (i : Nat) := lit T r (a (i+1)) (a i)

theorem pair (s : Word T r a u) (n : Nat) :
    u (n+2)*a (n+1)+u (n+1)*a (n+2)≤2*r*u (n+1)*u (n+2) := by
  have := s.bonds (n+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at this
  grind

theorem apart (s : Word T r a u) (n : Nat) (b : mark T r a n) :
    ¬mark T r a (n+1) ∧ ¬mark T r a (n+2) := by
  have := s.triple n
  have := s.triple (n+1)
  have := s.hu n
  have := s.hu (n+1)
  have := s.ha n
  have := s.ha (n+1)
  unfold mark lit at *
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

def Covered (T r : Int) (a u : Seq) (f : Price) : Prop :=
  limit T r f ∧ ∀ i, mark T r a i → mark T r a (i+3) →
    f (a (i+1)) (a i) - f (a (i+4)) (a (i+3)) ≤ (cost T r (u (i+1)) (u (i+2)) (u (i+3)):Rat)


noncomputable def lev (φ : Price) (T r : Int) (a : Seq) (i : Nat) :=
  if mark T r a i then V φ r (a (i+1)) (a i) else 0
def E (T r : Int) (a u : Seq) (i : Nat) :=
  edge T r (a (i+1)) (u (i+1)) (a (i+2)) (u (i+2))
noncomputable def left (T r : Int) (a u : Seq) (i : Nat) :=
  if mark T r a i then half T r (a (i+1)) (u (i+1)) (a i) else 0
noncomputable def right (T r : Int) (a u : Seq) (i : Nat) :=
  if mark T r a (i+3) then half T r (a (i+3)) (u (i+3)) (a (i+4)) else 0
noncomputable def near (T r : Int) (a u : Seq) (i : Nat) :=
  if mark T r a i then E T r a u i else if mark T r a (i+3) then E T r a u i/2 else 0
noncomputable def distant (T r : Int) (a u : Seq) (i : Nat) :=
  if mark T r a (i+3) then E T r a u (i+1) else if mark T r a i then E T r a u (i+1)/2 else 0

theorem pay {φ : Price} (s : Word T r a u) (h : Covered T r a u φ) (n : Nat) :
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
    have v := leave h.1 u0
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

-- The four possible claims on the edge from n+3 to n+4.
theorem allocation (s : Word T r a u) (n : Nat) :
    left T r a u (n+3)+near T r a u (n+2)+distant T r a u (n+1)+right T r a u n ≤ E T r a u (n+2) := by
  have h1 := apart s (n+1)
  have h2 := apart s (n+2)
  have h5 := apart s (n+4)
  have h3 := apart s (n+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2 h3 h5
  by_cases h : mark T r a (n+3)
  · have h4 := h3 h
    have l1 : ¬mark T r a (n+1) := fun f => (h1 f).2 h
    have l2 : ¬mark T r a (n+2) := fun f => (h2 f).1 h
    simp only [left,near,distant,right,Nat.add_assoc,Nat.reduceAdd,ite_eq_left h,
      ite_eq_right l1,ite_eq_right l2,ite_eq_right h4.1,ite_eq_right h4.2,E,edge]
    grind
  have e : 0≤E T r a u (n+2) := unmarked s.hr (s.hu (n+2)) (s.hu (n+3)) h
    (pair s (n+2)) (s.ha _) (s.ha _)
  simp only [left,near,distant,right,Nat.add_assoc,Nat.reduceAdd,ite_eq_right h]
  grind
end E612.Harbor
