import Charges
/-!
From the exact five-layer conditions to a pointwise ledger on the cycle.
All sequences are indexed by Nat. A positive period is imposed separately.
-/
namespace E612.Ledger
open Seams Contacts Mixed Envelope Charges
open scoped Classical
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
abbrev Seq := Nat → Int
variable {r L x y z R p q w i j : Int} {a u : Seq}

structure Word (r : Int) (a u : Seq) : Prop where
  hr : 16≤r
  ha : ∀ i, 1≤a i
  hu : ∀ i, 1≤u (i+1)
  triple : ∀ i, a i + a (i+1) + a (i+2) = 27*r-9+u (i+1)
  contacts : ∀ i, ∃ k, Count (a (i+1)) (u (i+1)) k ∧
    test r (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) k

def mark (r : Int) (a : Seq) (i : Nat) := lit r (a (i+1)) (a i)
def Light (r : Int) (a u : Seq) : Prop :=
  ∀ i, mark r a i → mark r a (i+3) →
    27≤u (i+1)+u (i+2)+u (i+3) ∨ 10*a (i+2)≤189*r-90

theorem pairOne (h : x≤i*p) (c : x+y-(2*r-i)*q≤i*p)
    (hp : 1≤p) (k : p≤q) : q*x+p*y≤2*r*p*q := by
  have := Seams.nn (show 0≤q-p by omega) (show 0≤i*p-x by omega)
  have := Seams.nn (show 0≤p by omega) (show 0≤i*p-(x+y-(2*r-i)*q) by omega)
  grind

theorem pair (s : Word r a u) (n : Nat) :
    u (n+2)*a (n+1)+u (n+1)*a (n+2)≤2*r*u (n+1)*u (n+2) := by
  obtain ⟨i,⟨_,_,l⟩,⟨_,v⟩⟩ := s.contacts n
  obtain ⟨j,⟨_,_,k⟩,⟨_,w⟩⟩ := s.contacts (n+1)
  by_cases d : u (n+1)≤u (n+2)
  · exact pairOne (r:=r) (y:=a (n+2)) l (by omega) (s.hu n) d
  have := pairOne (r:=r) (y:=a (n+1)) k (by omega) (s.hu (n+1))
    (show u (n+2)≤u (n+1) by omega)
  grind

theorem exactSide (s : Word r a u) (n : Nat) :
    contactSides r (a (n+1)) (a (n+3)) (u (n+1)) (u (n+2)) (u (n+3)) := by
  obtain ⟨i,⟨_,_,l⟩,v⟩ := s.contacts n
  obtain ⟨j,⟨_,_,k⟩,w⟩ := s.contacts (n+2)
  have := s.triple (n+1)
  exact ⟨i,j,l,k,necessary r _ _ _ _ _ _ _ _ _ _ _ i j (by grind) v w⟩

theorem apart (s : Word r a u) (n : Nat) (b : mark r a n) :
    ¬mark r a (n+1) ∧ ¬mark r a (n+2) := by
  have := s.triple n
  have := s.triple (n+1)
  have := s.hu n
  have := s.hu (n+1)
  unfold mark lit at *
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

def Covered (r : Int) (a u : Seq) (f : Price) : Prop :=
  limit r f ∧ ∀ i, mark r a i → mark r a (i+3) →
    f (a (i+1)) (a i) - f (a (i+4)) (a (i+3)) ≤ 12*(cost r (u (i+1)) (u (i+2)) (u (i+3)):Rat)

theorem of_light (s : Word r a u) (h : Light r a u) :
    Covered r a u (fun A B => (value r A B:Rat)) := by
  constructor
  · intro A B ha hb l
    have t := good r A B ⟨s.hr,ha,hb,l⟩
    have := Rat.intCast_le_intCast.mpr t.2.1
    have := Rat.intCast_le_intCast.mpr t.2.2.1
    grind
  intro n l f
  have j := pair s n
  have k := pair s (n+1)
  have t := s.triple n
  have b := s.triple (n+1)
  have c := s.triple (n+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c k
  have v := Envelope.transfer (r:=r) (L:=a n) (x:=a (n+1)) (y:=a (n+2)) (z:=a (n+3))
    (R:=a (n+4)) (p:=u (n+1)) (q:=u (n+2)) (w:=u (n+3))
    ⟨⟨s.hr,s.ha n,s.ha _,s.ha _,s.ha _,s.ha _,s.hu n,s.hu (n+1),s.hu (n+2),b,
       by omega,by omega,j,by grind,l,f⟩,fun _ => exactSide s n,h n l f⟩
  have := Rat.intCast_le_intCast.mpr v
  grind

noncomputable def lev (φ : Price) (r : Int) (a : Seq) (i : Nat) :=
  if mark r a i then V φ r (a (i+1)) (a i) else 0
def E (r : Int) (a u : Seq) (i : Nat) :=
  edge r (a (i+1)) (u (i+1)) (a (i+2)) (u (i+2))
noncomputable def left (r : Int) (a u : Seq) (i : Nat) :=
  if mark r a i then half r (a (i+1)) (u (i+1)) (a i) else 0
noncomputable def right (r : Int) (a u : Seq) (i : Nat) :=
  if mark r a (i+3) then half r (a (i+3)) (u (i+3)) (a (i+4)) else 0
noncomputable def near (r : Int) (a u : Seq) (i : Nat) :=
  if mark r a i then E r a u i else if mark r a (i+3) then E r a u i/2 else 0
noncomputable def far (r : Int) (a u : Seq) (i : Nat) :=
  if mark r a (i+3) then E r a u (i+1) else if mark r a i then E r a u (i+1)/2 else 0

theorem pay {φ : Price} (s : Word r a u) (h : Covered r a u φ) (n : Nat) :
    lev φ r a n-lev φ r a (n+3) ≤ left r a u n+near r a u n+far r a u n+right r a u n := by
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
  by_cases l : mark r a n
  · by_cases f : mark r a (n+3)
    · have v := double (f:=φ) (r:=r) (L:=a n) (x:=a (n+1)) (y:=a (n+2)) (z:=a (n+3))
        (R:=a (n+4)) (p:=u (n+1)) (q:=u (n+2)) (w:=u (n+3))
        ⟨s.hr,s.ha n,s.ha _,s.ha _,s.ha _,s.ha _,s.hu n,s.hu (n+1),s.hu (n+2),b,
          by omega,by omega,j,by grind,l,f⟩ (h.2 n l f)
      simp only [lev,left,right,near,far,ite_eq_left l,ite_eq_left f,E,edge]
      grind
    have u0 : Endpoint.Window r (a (n+4)) (a (n+3)) (a (n+2)) (a (n+1)) (a n)
        (u (n+3)) (u (n+2)) (u (n+1)) := by
      refine ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu (n+2),s.hu (n+1),s.hu n,
        by omega,by omega,by omega,k',by grind,?_,?_⟩
      all_goals unfold mark lit at l f; simp only [Nat.add_assoc,Nat.reduceAdd] at f; omega
    have v := leave h.1 u0
    simp only [lev,left,right,near,far,ite_eq_left l,ite_eq_right f,E,edge]
    unfold single edge at v
    grind
  by_cases f : mark r a (n+3)
  · have u0 : Endpoint.Window r (a n) (a (n+1)) (a (n+2)) (a (n+3)) (a (n+4))
        (u (n+1)) (u (n+2)) (u (n+3)) :=
      ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu n,s.hu (n+1),s.hu (n+2),
        b,by omega,by omega,j,by grind,f,l⟩
    have v := enter h.1 u0
    simp only [lev,left,right,near,far,ite_eq_right l,ite_eq_left f,E,edge]
    unfold single edge at v
    grind
  simp only [lev,left,right,near,far,ite_eq_right l,ite_eq_right f]
  grind

-- The four possible claims on the edge from n+3 to n+4.
theorem cover (s : Word r a u) (n : Nat) :
    left r a u (n+3)+near r a u (n+2)+far r a u (n+1)+right r a u n ≤ E r a u (n+2) := by
  have h1 := apart s (n+1)
  have h2 := apart s (n+2)
  have h5 := apart s (n+4)
  have h3 := apart s (n+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2 h3 h5
  by_cases h : mark r a (n+3)
  · have h4 := h3 h
    have l1 : ¬mark r a (n+1) := fun f => (h1 f).2 h
    have l2 : ¬mark r a (n+2) := fun f => (h2 f).1 h
    simp only [left,near,far,right,Nat.add_assoc,Nat.reduceAdd,ite_eq_left h,
      ite_eq_right l1,ite_eq_right l2,ite_eq_right h4.1,ite_eq_right h4.2,E,edge]
    grind
  have e : 0≤E r a u (n+2) := unmarked s.hr (s.hu (n+2)) (s.hu (n+3)) h
    (pair s (n+2)) (s.ha _) (s.ha _)
  simp only [left,near,far,right,Nat.add_assoc,Nat.reduceAdd,ite_eq_right h]
  grind
end E612.Ledger

