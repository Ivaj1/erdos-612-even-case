import AscentAccount
import AscentTwo
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

theorem extraTwo (s : Word r a u) (pa : per (3*k+2) a) (pu : per (3*k+2) u)
    (bad : total a 0 (3*k+2)<9*r*(3*k+2:Nat)) :
    99*r-149≤72*(k:Int) := by
  obtain ⟨j,l,_,_,hq,_⟩:=critical s pa pu bad
  have g : E r a j (3*k+2)≤ -1 := by rw [(round (r:=r) pa j).1];omega
  have o : a (j+(3*k+2)+1)=a (j+1) := by rw [show j+(3*k+2)+1=j+1+(3*k+2) by omega,pa]
  have hr:=s.hr;have b:=s.hu j
  unfold small S at l
  by_cases e : ∀ i, i≤k → a (j+3+3*i)≤11*r-9
  · have t:=reverseTravel s e
    unfold toll2 place cap at t
    rw [show j+3+1=j+4 by omega,show j+3+3*0=j+3 by omega,show j+3+3*k=j+(3*k+2)+1 by omega,o] at t
    obtain ⟨v,w⟩:=ends s j k
    rw [o] at w
    have d:=s.triple j;have f:=s.triple (j+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at f
    omega
  simp only [Classical.not_forall,Int.not_le] at e
  obtain ⟨m,e,w⟩:=e
  have :=middle (j:=j) s e;omega

theorem period (s : Word r a u) (pa : per n a) (pu : per n u)
    (bad : total a 0 n<9*r*n) :
    29*r+67≤8*(n:Int) ∧ 297*r-157≤80*(n:Int) ∧ 1869*r-2992≤500*(n:Int) := by
  obtain ⟨v,w⟩:=Excursion.period s pa pu bad
  refine ⟨v,w,?_⟩
  by_cases hr : 45≤r
  · obtain ⟨k,e⟩|⟨k,e⟩|⟨k,e⟩:=tricho n
    · subst n;have :=multiple s pa pu bad;omega
    · subst n;have :=extraOne s hr pa pu bad;omega
    · subst n;have :=extraTwo s pa pu bad;omega
  omega
end E612.Ascent
