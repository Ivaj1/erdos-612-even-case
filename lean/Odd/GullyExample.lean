import Odd.GullyWords
import Odd.GullyData
import Odd.GullyTile

/-! One nonconstant row of the 196–198 proof data, checked directly from
a single relative cut. The unadjusted range inequality fails here. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open Fixed Finset
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem sampleBounds : Scheduled 196 198 24 10 2 ∧ Edges 196 198 24 10 2 182 2101 2107 := by
  constructor
  · constructor
    all_goals decide +kernel
  constructor
  · constructor
    · constructor <;> decide +kernel
    intro _
    decide +kernel
  · constructor
    · constructor <;> decide +kernel
    intro _
    decide +kernel
  · decide
  · intro e
    exact (by decide +kernel : ¬ 10*182 ≤ den 196 198 (2101-1) 182 10 * 2) e.1.right
  intro e
  have i := (e.2 (by decide +kernel)).1
  exact (by decide +kernel :
    ¬ (182+24=10+1 ∨ (24-1)*den 196 198 (2107+1) 182 10 < 10*(2107+1))) i

theorem sampleWord :
    Covers (stream196.rate 196 198) 24 10 2 182 (budget 196 24 10 2) 2107 2101
      (decode 196 2101 [107]) := by
  rw [decode]
  change Covers _ _ _ _ _ _ _ _ [(2107,some (slope 196 11))]
  rw [Covers.eq_def]
  refine ⟨by decide,le_rfl,?_,by rw [Covers];decide⟩
  change Tilt (stream196.rate 196 198) 24 10 2 182 2101 2107 (budget 196 24 10 2) (slope 196 11)
  intro e
  rw [show e=(by decide : 2101≤2107) by exact Subsingleton.elim _ _]
  decide +kernel

theorem sampleZeroFails :
    ¬ Tilt (stream196.rate 196 198) 24 10 2 182 2101 2107 (budget 196 24 10 2) 0 := by
  intro t
  have e := t (by decide)
  revert e
  decide +kernel

theorem samplePayment {x : ℕ} (h : Active 196 198 24 10 2 x 182) :
    Paid (stream196.rate 196 198) 196 x (182+24-10) (x+2-10) 182 24 10 2 := by
  have bounds := sampleBounds.2.mem.mp h
  apply (paid_iff (by decide)).2
  have eq : ∀ i, 2101 ≤ i → i ≤ 2107 →
      changeAt (stream196.rate 196 198) 24 10 2 i 182 ≤ budget 196 24 10 2 := by
    intro i l u
    have t := sampleWord
    rw [decode] at t
    change Covers _ _ _ _ _ _ _ _ [(2107,some (slope 196 11))] at t
    rw [Covers.eq_def] at t
    exact Tilt.bound (c:=slope 196 11) t.2.2.1 l u
  exact eq x bounds.1 bounds.2

end E612.Odd.Cross.Strip.Slab.Gully
