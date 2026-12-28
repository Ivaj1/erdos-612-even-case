import Winding
import ExactFlow
import Mirror
import Fours
import TripleLift
/-! The positive statements and the exact scope of the residual problem. -/
namespace E612.Balance
open HalfCore Excursion
open Ledger (Word)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {M r : Int} {a u g : HalfCore.Seq} {j n k l : Nat}

theorem fromPhysical (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) : Word r a u := by
  refine ⟨hr,ha,fun i => hu _,fun i=>?_,fun i=>?_⟩
  · have := tr i; omega
  obtain ⟨k,l,f,h,t⟩ := cc i
  have v : 1≤k := by
    by_cases e : k≤0
    · have := Int.mul_nonneg (show 0≤ -k by omega) (Int.le_of_lt (hu (i+1)))
      have := ha (i+1)
      grind
    omega
  exact ⟨k,⟨v,l,f⟩,h,t⟩

theorem fourFromChecks (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (pa : per n a) (pu : per n u)
    (e : Fours.admissible r a u) : 9*r*n≤total a 0 n :=
  Fours.four (fromPhysical hr ha hu tr cc) pa pu e

theorem allAtLeastFour (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 4≤u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (pa : per n a) (pu : per n u) :
    9*r*n≤total a 0 n :=
  fourFromChecks hr ha (fun i=>by have := hu i; omega) tr cc pa pu
    (fun _ _ _ => .inl ⟨hu _,hu _⟩)

theorem residualCase (s : Word r a u) (pa : per n a) (pu : per n u)
    (bad : total a 0 n<9*r*n) :
    (∃ j, Ledger.mark r a j ∧ Ledger.mark r a (j+3) ∧
      (u (j+1)≤3 ∨ u (j+3)≤3) ∧ u (j+1)+u (j+2)+u (j+3)≤30) ∧
    (∃ i, seed u i ∧ ready r a i ∧ ready r a (i+3) ∧ inner r a u i) ∧
    ∀ {i b}, Parts r a u i n b → b≤ -624 := by
  obtain ⟨⟨i,h⟩,all⟩ := missing s pa pu bad
  refine ⟨?_,⟨i,h,seeded s h.1 h.2⟩,all⟩
  apply Classical.byContradiction
  intro e
  apply Int.not_le_of_gt bad
  apply Fours.four s pa pu
  intro j x y
  by_cases h : 31≤u (j+1)+u (j+2)+u (j+3)
  · exact .inr h
  left
  have v : ¬(u (j+1)≤3 ∨ u (j+3)≤3) := fun d => e ⟨j,x,y,d,by omega⟩
  omega
end E612.Balance
