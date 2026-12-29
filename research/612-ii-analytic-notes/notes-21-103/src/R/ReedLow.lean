import ReedBuild
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

theorem low (ht : tail t n ∧ t≤42) (f : 8*t=5*P+4) :
    build t 2 1 1 2 2 1 1 1 (P+1) (P+1) P n := by
  unfold tail at ht
  unfold build
  dsimp only
  constructor
  all_goals try rfl
  all_goals try unfold usable
  all_goals try apply Span.mk
  all_goals try unfold usable
  all_goals repeat' apply And.intro
  all_goals first | omega | grind -ring (liaSteps := 24000)
end E612.Reed
