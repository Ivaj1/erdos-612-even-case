import QuoinTest
import CantRise
namespace E612.Cant
open Large Pairing Oblique Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Price} {v M : Int}

theorem necessary (hr : 288≤r) (g : Quoin.alternating r 9 P) :
    ∃ L d : Int, 1<L ∧ 144*(L-1)≤10*r ∧ 14≤d ∧ d+2*L≤8*r+2 ∧
      r<3000*(H P L d-H P 1 d) := by
  obtain ⟨L,d,l,v,a,e,k⟩:=variation hr (allEdges (Quoin.test.mpr g))
  unfold H at k
  dsimp only at k
  have t : 1<L := by
    by_cases w : L=1
    · subst L;omega
    omega
  exact ⟨L,d,t,v,a,e,by unfold H;omega⟩

variable {T : Int}
theorem nine (hr : 288≤r) (h : Quoin.Clock r 9 T j) :
    ¬Counter r 9 ↔ ∃ P, Quoin.alternating r 9 P ∧
      (∀ L x, 9-Quoin.bound T j L x≤P L x ∧ P L x≤Quoin.bound T j x L) ∧
      ∃ L d : Int, 1<L ∧ 144*(L-1)≤10*r ∧ 14≤d ∧ d+2*L≤8*r+2 ∧
        r<3000*(H P L d-H P 1 d) := by
  constructor
  · intro p
    obtain ⟨P,g,k⟩:=(Quoin.sharp h).mp p
    exact ⟨P,g,k,necessary hr g⟩
  · rintro ⟨P,g,_⟩
    exact (Quoin.criterion h.range).mpr ⟨P,g⟩
end E612.Cant
