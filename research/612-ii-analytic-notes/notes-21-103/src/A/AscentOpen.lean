import AscentFinal
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

theorem transitLow (s : Word r a u) (lowY : ∃ l, l<k ∧ 13*a (i+3*l+2)≤120*r+8) :
    21*r-9≤8*k+E r a i (3*k)+a i+a (i+3*k+1) ∨
    4*(cut r a i+cut r a (i+3*k))-98*r≤
      30*k+30*E r a i (3*k)+6*(D a (i+3*k)-D a i) := by
  by_cases g : ∀ l, l<k → 6*r+2≤a (i+3*l+2)
  · obtain ⟨l,m,h⟩:=lowY
    have e:=over s g (show l≤k by omega)
    have z : top r a i l=0 := by
      have :=s.triple (i+3*l);have :=s.hu (i+3*l);have :=s.hr
      unfold top lift cut S;omega
    rw [z] at e
    unfold toll top lift at e
    rw [Nat.mul_zero,Nat.add_zero] at e
    have v := slide r a i k
    have t := slide r a (i+1) k
    rw [show i+1+3*k=i+3*k+1 by omega,show i+1+1=i+2 by omega] at t
    have q : phase r a (i+1) k=E r a i (3*k)+9*k := by
      unfold phase Excursion.E
      rw [show ((3*k:Nat):Int)=3*(k:Int) by omega]
      grind
    right;unfold D;omega
  simp only [Classical.not_forall,Int.not_le] at g
  obtain ⟨l,m,w⟩:=g
  have e:=Excursion.run (j:=i) s (h:=l) (k:=k) (by omega)
  have :=s.triple (i+3*l);have :=s.hu (i+3*l)
  left;unfold S at e;omega

theorem openZero (s : Word r a u) (neg : G r a i (3*k)<0)
    (l : small r a i) (f : small r a (i+3*k)) :
    1029*r-3500≤1040*(k:Int) := by
  have :=s.ha i;have :=s.ha (i+1);have :=s.ha (i+3*k);have :=s.ha (i+3*k+1)
  obtain ⟨j,b,c,_⟩:=phaseZero s neg
  have e:=transitLow s (k:=k) (i:=i) ⟨j,b,c⟩
  unfold cut S at e;unfold small S at l f;unfold G D at neg
  unfold D at e
  have :=s.hr;omega

theorem openOne (s : Word r a u) (neg : G r a i (3*k+1)<0)
    (l : small r a i) (f : small r a (i+(3*k+1))) :
    639*r-3500≤1040*(k:Int) := by
  have :=s.ha (i+1);have :=s.ha (i+(3*k+1))
  have :=s.hu i
  have e:=phaseOne s neg
  unfold T D at e;unfold small S at l f;omega

theorem openTwo (s : Word r a u) (neg : G r a i (3*k+2)<0)
    (l : small r a i) (f : small r a (i+(3*k+2))) :
    899*r-4700≤1040*(k:Int) := by
  have :=s.ha (i+1);have :=s.ha (i+(3*k+2))
  have hr:=s.hr;have b:=s.hu i;have q:1≤u (i+2):=s.hu (i+1)
  unfold small S at l f;unfold G D at neg
  by_cases e : ∀ h, h≤k → a (i+3+3*h)≤11*r-9
  · have t:=reverseTravel s e
    unfold toll2 place cap at t
    rw [show i+3+1=i+4 by omega,show i+3+3*0=i+3 by omega,show i+3+3*k=i+(3*k+2)+1 by omega] at t
    obtain ⟨v,w⟩:=ends s i k
    have d:=s.triple i;have g:=s.triple (i+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at g
    omega
  simp only [Classical.not_forall,Int.not_le] at e
  obtain ⟨m,e,w⟩:=e
  have :=middle (j:=i) s e;omega
end E612.Ascent
