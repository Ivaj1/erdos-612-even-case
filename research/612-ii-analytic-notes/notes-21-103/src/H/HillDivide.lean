import HillCheap
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

def fast (r : Int) (u : Harbor.Seq) (i k : Nat) :=
  ∀ j, j<k → easy r u (i+3*j)

theorem divide (r : Int) (u : Harbor.Seq) (i k : Nat) :
    fast r u i k ∨ ∃ l b t : Nat, k=l+(b+1)+t ∧ fast r u i l ∧
       fast r u (i+3*(l+(b+1))) t ∧ ¬easy r u (i+3*l) ∧ ¬easy r u (i+3*(l+b)) := by
  induction k generalizing i with
  | zero => left;intro j b;omega
  | succ k ih =>
    have extend {l : Nat} (h : easy r u i) (f : fast r u (i+3) l) : fast r u i (l+1) := by
      intro j g
      cases j with
      | zero => exact h
      | succ m =>
        rw [show i+3*(m+1)=i+3+3*m by omega]
        exact f m (by omega)
    rcases ih (i+3) with v|⟨l,b,t,e,a,c,h,f⟩
    · by_cases p : easy r u i
      · exact Or.inl (extend p v)
      exact Or.inr ⟨0,0,k,by omega,by intro j z;omega,v,p,p⟩
    right
    by_cases p : easy r u i
    · refine ⟨l+1,b,t,by omega,extend p a,?_,?_,?_⟩
      · rw [show i+3*(l+1+(b+1))=i+3+3*(l+(b+1)) by omega];exact c
      · rw [show i+3*(l+1)=i+3+3*l by omega];exact h
      rw [show i+3*(l+1+b)=i+3+3*(l+b) by omega];exact f
    refine ⟨0,l+b+1,t,by omega,by intro j z;omega,?_,p,?_⟩
    · rw [show i+3*(0+(l+b+1+1))=i+3+3*(l+(b+1)) by omega];exact c
    rw [show i+3*(0+(l+b+1))=i+3+3*(l+b) by omega];exact f

theorem breakAt (u : Harbor.Seq) (i l t : Nat) (F : Nat → Rat) :
    charge F i (l+t)=charge F i l+charge F (i+3*l) t ∧
    earn u i (l+t)=earn u i l+earn u (i+3*l) t ∧
    loss u i (l+t)=loss u i l+loss u (i+3*l) t := by
  induction l generalizing i with
  | zero => simp [charge,earn,loss];grind
  | succ l ih =>
    rw [show l+1+t=l+t+1 by omega,show i+3*(l+1)=i+3+3*l by omega]
    simp only [charge.eq_2,earn.eq_2,loss.eq_2]
    obtain ⟨e,h,f⟩:=ih (i+3)
    grind

theorem nnEL (u : Harbor.Seq) (i k : Nat) : 0≤earn u i k ∧ 0≤loss u i k := by
  induction k generalizing i with
  | zero => simp [earn,loss]
  | succ k ih => have := ih (i+3);rw [earn,loss];omega

theorem atStep (v : segment (chooseMark r a) i k) (p : loss u i k=0) {j : Nat} (h : j<k) :
    edge (chooseMark r a) (i+3*j) ∧ 0≤diff u (i+3*j) ∧ diff u (i+3*j)≤earn u i k := by
  have e := v j h
  refine ⟨e,?_⟩
  obtain ⟨_,a1,b1⟩:=breakAt u i j (1+(k-(j+1))) (fee r u)
  rw [show j+(1+(k-(j+1)))=k by omega,show 1+(k-(j+1))=(k-(j+1))+1 by omega] at a1 b1
  rw [earn.eq_2 (i:=i+3*j)] at a1
  rw [loss.eq_2 (i:=i+3*j)] at b1
  have := nnEL u i j;have := nnEL u (i+3*j+3) (k-(j+1));omega

theorem quick (s : Word 9 r a u) (v : segment (chooseMark r a) i k) (q : fast r u i k) :
    4*(earn u i k:Rat)≤charge (fee r u) i k ∧
    front r a (i+3*k)≤front r a i+25*earn u i k ∧
    rear r a i≤rear r a (i+3*k)+25*earn u i k := by
  induction k generalizing i with
  | zero => simp [earn,charge]
  | succ k ih =>
    have z : fast r u (i+3) k := by
      intro j h;rw [show i+3+3*j=i+3*(j+1) by omega];exact q (j+1) (by omega)
    obtain ⟨g,t,f⟩:=ih (tail v).2 z
    have d : easy r u i := q 0 (by omega)
    have e := make s (tail v).1
    obtain ⟨l,h⟩:=d
    rw [charge,earn,Int.max_eq_right (show 0≤diff u i by omega),show i+3*(k+1)=i+3+3*k by omega]
    have b : front r a (i+3)-front r a i≤25*diff u i := rise e (by unfold diff at l;omega)
    have y : rear r a i-rear r a (i+3)≤25*diff u i := by
      have := rise (flip e) (by unfold diff at l;omega)
      unfold rear diff;simp only [Nat.add_assoc,Nat.reduceAdd];omega
    exact ⟨by grind,by omega,by omega⟩
end E612.Hill
