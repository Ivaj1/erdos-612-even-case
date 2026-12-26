import Odd.PrismBridge
import Odd.PrismClaim

/-! Use a witness on one triangle to pay a transfer to another one.
The centre of either interval can move by at most twice the rate. -/
namespace E612.Odd.Prism
open Hex
open Joint (Spec Sheet)
set_option maxHeartbeats 2800000
variable {a : Spec} {w : ℕ} {z z' c c' x y v : ℤ}

theorem couple (hx : Window a w z c x) (hy : Window a w z' c' y)
    (ne : w ≠ a.t) (flat : a.t < w → z=0 ∧ z'=0)
    (shift : z-z' ≤ 2*rate a w)
    (step : v-x+a.credit w ≤ c)
    (bound : v ≤ a.budget) (nonneg : 0 ≤ y) :
    v-y+a.credit w-((price a w:ℤ)+rate a w) ≤ min c c' := by
  have eq : (money a w:ℤ) = a.budget+(a.credit w:ℤ) := by unfold money;push_cast;rfl
  by_cases main : w<a.t ∨ both a w
  · have low := hy.2.2 main
    have high := hx.2.2 main
    apply le_min
    · linarith only [step,hx.1,low.1,shift]
    · linarith only [step,high.2,hy.2.1,shift]
  · have gt : a.t < w := by omega
    have zero := flat gt
    have hx1 := hx.1
    have hy2 := hy.2.1
    have close : top a w ≤ 2*price a w := le_of_not_gt (fun h => main (Or.inr ⟨gt,h⟩))
    have : 0 ≤ (rate a w:ℤ) := by omega
    apply le_min
    · omega
    · omega

theorem linked {ρ : Plan} (T : Sheet ρ.s) (ok : Fitted T) : Linked ρ T := by
  intro j l h u w hj hj' hl hl' hh hh' hs ht hu hu' hw hw' diff adm
  have h₁ := ok hj hj' hl hl' hw hw' diff adm.1
  have h₂ := ok hj hj' hh hh' hw hw' diff adm.1
  apply couple h₁ h₂ diff
  · intro gt; simp [rate,not_lt.mpr gt.le]
  · have move : l-h ≤ 2 := by
      unfold orient at hs ht
      split at hs <;> split_ifs at ht <;> omega
    rw [← sub_mul, show l+j-2847-(h+j-2847) = l-h by omega]
    exact mul_le_mul_of_nonneg_right move (by omega)
  · exact T.transfer hj hj' hl hl' hu hu' hw hw' adm
  · exact (T.G_bounds _ _ _).2
  · exact (T.G_bounds _ _ _).1

theorem uniform {ρ : Plan} {r : ℕ} {P : ℕ → ℕ}
    (hp : Safe ρ) (paid : Funded ρ) (good : Good ρ.s) (anc : Adaptive.Anchor P)
    (old : Joint.Rows ρ.s P 60) (witness : Rows ρ.s P 60) (hr : ρ.rank ≤ r) :
    Claim r (ρ.s.t*(3*r-1)) :=
  verified hp paid _ (linked _ (fitted old good hp.2.1 anc witness)) hr

end E612.Odd.Prism
