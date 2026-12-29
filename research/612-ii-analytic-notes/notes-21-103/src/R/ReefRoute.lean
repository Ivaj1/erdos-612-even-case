import ReefBank
namespace E612.Reef
open Bridge Harbor Link Hill
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r A B : Int} {i j n k m : Nat} {a u : Harbor.Seq}

variable {M : Nat → Prop}

theorem firstCut (h : 0<m) (b : M (i+m)) :
    ∃ g, 0<g ∧ g≤m ∧ M (i+g) ∧ ∀ j, 0<j → j<g → ¬M (i+j) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases l : ∃ j, 0<j ∧ j<m ∧ M (i+j)
    · obtain ⟨j,hj,jm,hv⟩:=l
      obtain ⟨g,v,t,hc,rng⟩:=ih j jm hj hv
      exact ⟨g,v,by omega,hc,rng⟩
    exact ⟨m,h,by omega,b,fun j v t x => l ⟨j,v,t,x⟩⟩

theorem splitArc (w : Apart M) (h : 0<m)
    (b : M (i+3)) (v : ¬M (i+m)) (t : M (i+m+3)) :
    ∃ k g, 3*k+g≤m ∧ segment M (i+3) k ∧ ¬M (i+6+3*k) ∧
      Hole M (i+3+3*k) g ∧ ¬M (i+(3*k+g)) := by
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    have e := w _ b
    have sz : 4≤m := by
      by_cases l : m=1
      · rw [show i+m+3=i+3+1 by omega] at t;exact False.elim (e.1 t)
      by_cases l2 : m=2
      · rw [show i+m+3=i+3+2 by omega] at t;exact False.elim (e.2 t)
      have h3 : m≠3 := by intro l;subst m;exact v b
      omega
    by_cases d : M (i+6)
    · obtain ⟨k,g,q,p,x,y,z⟩:=ih (m-3) (by omega) (i:=i+3) (by omega) d
        (by rw [show i+3+(m-3)=i+m by omega];exact v)
        (by rw [show i+3+(m-3)=i+m by omega];exact t)
      refine ⟨k+1,g,by omega,?_,?_,?_,?_⟩
      · intro j l
        cases j with
        | zero => exact ⟨b,d⟩
        | succ j =>
          rw [show i+3+3*(j+1)=i+3+3+3*j by omega]
          exact p j (by omega)
      · rw [show i+6+3*(k+1)=i+3+6+3*k by omega];exact x
      · rw [show i+3+3*(k+1)=i+3+3+3*k by omega];exact y
      rw [show i+(3*(k+1)+g)=i+3+(3*k+g) by omega];exact z
    obtain ⟨g,hg,gm,left,inside⟩:=firstCut (M:=M) (i:=i+3) h
      (by rw [show i+3+m=i+m+3 by omega];exact t)
    have sz1 : 4≤g := by
      have t1 : g≠1 := by intro l;subst g;exact e.1 left
      have t2 : g≠2 := by intro l;subst g;exact e.2 left
      have t3 : g≠3 := by intro l;subst g;exact d left
      omega
    refine ⟨0,g,by omega,by intro j l;omega,d,⟨sz1,b,left,inside⟩,?_⟩
    rw [show i+(3*0+g)=i+3+(g-3) by omega]
    exact inside _ (by omega) (by omega)

def Clear (r : Int) (a u : Harbor.Seq) (n : Nat) := ∀ i k, k<n →
  ¬chooseMark r a i → chooseMark r a (i+3) → segment (chooseMark r a) (i+3) k →
  ¬chooseMark r a (i+6+3*k) →
  enter r a (i+3)+leave r a (i+3+3*k)≤2*net u (i+3) k

theorem route (s : Word 9 r a u) (ap : Apart (chooseMark r a))
    (ok : Clear r a u n) (l : m≤n)
    (st : ¬chooseMark r a i) (b : chooseMark r a (i+3))
    (v : ¬chooseMark r a (i+m)) (t : chooseMark r a (i+m+3)) :
    enter r a (i+3)≤2*massAt u (i+3) m+enter r a (i+m+3) := by
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    by_cases f : m=0
    · subst m;simp [massAt,HalfCore.total]
    obtain ⟨k,g,q,p,x,y,z⟩:=splitArc ap (by omega : 0<m) b v t
    have := y.long
    have j := ok i k (by omega) st b p x
    have d := holePaid s y
    have hh : chooseMark r a (i+(3*k+g)+3) := by
      rw [show i+(3*k+g)+3=i+3+3*k+g by omega]
      exact y.right
    have rest := ih (m-(3*k+g)) (by omega) (i:=i+(3*k+g)) (by omega) z hh
      (by rw [show i+(3*k+g)+(m-(3*k+g))=i+m by omega];exact v)
      (by rw [show i+(3*k+g)+(m-(3*k+g))=i+m by omega];exact t)
    rw [show i+(3*k+g)+(m-(3*k+g))=i+m by omega,show i+(3*k+g)+3=i+3+3*k+g by omega] at rest
    have h0 := adding u (i+3) (3*k+g) (m-(3*k+g))
    rw [show 3*k+g+(m-(3*k+g))=m by omega,adding,netSum,show i+3+(3*k+g)=i+3+3*k+g by omega] at h0
    omega
end E612.Reef
