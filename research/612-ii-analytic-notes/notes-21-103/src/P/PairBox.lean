import PairData
namespace E612.Pairing
open E612.Large
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {t P H A B p q u v z w x y f g : Int}

theorem lower (s : Facts t P H A B p q u v z w) :
    1≤H ∧ H≤4 ∧ 1≤P ∧ 8*t+P-H≤6*P ∧
    1≤A ∧ A≤16*t ∧ 1≤B ∧ B≤16*t ∧ 1≤8*t-H+p-A ∧ 8*t-H+p-A≤16*t ∧
    1≤8*t-H+u-B ∧ 8*t-H+u-B≤16*t ∧ 1≤z ∧ z≤16*t := by
  rcases s with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  repeat' apply And.intro
  all_goals omega

theorem classes (s : Facts t P H A B p q u v z w) :
    1≤p ∧ 1≤q ∧ 1≤u ∧ 1≤v ∧ 1≤w ∧ A≤2*p ∧ B≤2*u ∧
    8*t-H+p-A≤4*q ∧ 8*t-H+u-B≤4*v ∧ z≤2*w := by
  have := lower s
  rcases s with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  repeat' apply And.intro
  all_goals omega

theorem outside (s : Facts t P H A B p q u v z w) :
    ∀ X, X=A+(P-H) ∨ X=A+2*(P-H) ∨ X=B+(P-H) →
    1≤X ∧ X≤5*P ∧ 1≤8*t+P-H-X ∧ 8*t+P-H-X≤5*P ∧ 5*P≤16*t := by
  rcases s with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  clear f g h i j k
  intro X v
  repeat' apply And.intro
  all_goals omega

def minus (t P H A p v : Int) := H+6*P+p+A+2*v-15*t


end E612.Pairing
