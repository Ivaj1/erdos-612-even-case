import BoxRank
namespace E612.Boxes
open HalfCore
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false
variable {r d x y z p q w k m t l j u v a b c : Int} {n : Nat}

def ok (r x y z p q w : Int) := Contact r x y z p q w ((y-1)/q+1)

def demo (r : Int) : Prop :=
  ok r (10*r+230) (10*r-68) (10*r-86) 402 86 13 ∧
  ok r (10*r-68) (10*r-86) (10*r+157) 86 13 18 ∧
  ok r (10*r-86) (10*r+157) (10*r-63) 13 18 7 ∧
  ok r (10*r+157) (10*r-63) (10*r-97) 18 7 80 ∧
  ok r (10*r-63) (10*r-97) (10*r+230) 7 80 373 ∧
  ok r (10*r-97) (10*r+230) (10*r+230) 80 373 402 ∧
  ok r (10*r+230) (10*r+230) (10*r-68) 373 402 86

theorem roundLoss (hr : 10≤r) :
    ok r (10*r+157) (10*r-63) (10*r-97) 18 7 80 ↔ 11*((-3*r)%7)≤2*r+35 := by
  have h : (10*r-63-1)/7= r-10-((-3*r)/7) := by omega
  unfold ok Contact
  omega

theorem remainder (hr : 10≤r) : 11*((-3*r)%7)≤2*r+35 ↔ r≠12 := by
  by_cases h : 16≤r
  · omega
  rcases (show r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem data (hr : 10≤r) :
    (10*r+230)+(10*r-68)+(10*r-86)=10*(3*r-1)+86 ∧
    (10*r-68)+(10*r-86)+(10*r+157)=10*(3*r-1)+13 ∧
    (10*r-86)+(10*r+157)+(10*r-63)=10*(3*r-1)+18 ∧
    (10*r+157)+(10*r-63)+(10*r-97)=10*(3*r-1)+7 ∧
    (10*r-63)+(10*r-97)+(10*r+230)=10*(3*r-1)+80 ∧
    (10*r-97)+(10*r+230)+(10*r+230)=10*(3*r-1)+373 ∧
    (10*r+230)+(10*r+230)+(10*r-68)=10*(3*r-1)+402 ∧
    (1≤(10*r-68) ∧ (10*r-68)≤2*(10*(3*r-1))) ∧
    (1≤(10*r-86) ∧ (10*r-86)≤2*(10*(3*r-1))) ∧
    (1≤(10*r+157) ∧ (10*r+157)≤2*(10*(3*r-1))) ∧
    (1≤(10*r-63) ∧ (10*r-63)≤2*(10*(3*r-1))) ∧
    (1≤(10*r-97) ∧ (10*r-97)≤2*(10*(3*r-1))) ∧
    (1≤(10*r+230) ∧ (10*r+230)≤2*(10*(3*r-1))) ∧
    (1≤(10*r+230) ∧ (10*r+230)≤2*(10*(3*r-1))) ∧
    (10*r-68)+(10*r-86)+(10*r+157)+(10*r-63)+(10*r-97)+(10*r+230)+(10*r+230)=10*r*7+303 := by omega

theorem demoExact (hr : 10≤r) : demo r ↔ r≠12 := by
  constructor
  · intro h; exact (remainder hr).mp ((roundLoss hr).mp h.2.2.2.1)
  intro e
  unfold demo
  refine ⟨?_,?_,?_,(roundLoss hr).mpr ((remainder hr).mpr e),?_,?_,?_⟩
  all_goals unfold ok Contact
  all_goals omega

theorem impossibleChoice :
    ¬ ∃ m, Forms 12 277 57 23 18 7 80 m := by
  rintro ⟨m,h⟩;have := h.base;have := h.left;omega
end E612.Boxes
