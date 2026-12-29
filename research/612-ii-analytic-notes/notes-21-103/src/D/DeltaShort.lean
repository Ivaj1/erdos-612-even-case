import DeltaThird
namespace E612.Delta
open Large
set_option maxHeartbeats 8500000
set_option maxRecDepth 8000
variable {t P H A B p q u v z w x y f g : Int}

theorem thirdCaps (ht : 57≤t) (h : -2≤8*t-5*P ∧ 8*t-5*P≤2 ∧ 1≤H ∧ H≤2 ∧ 8*t-5*P≤H)
    (h1 : 23*u≤24*t+H ∧ 24*t+H≤23*u+22) (h2 : B=2*u) (h3 : A=8*t+3*H-3*P-B)
    (h4 : A≤2*p ∧ 8*t+3*H-4*A≤5*p ∧ p≤2*t)
    (h5 : 8*t-H-u≤4*v ∧ 5*u-H≤3*v ∧ v≤2*t)
    (h6 : z=H+v-u) (h7 : w=v+z-B) (h8 : q=p+A-H) : Short t P H A B p q u v z w := by
  refine ⟨by omega,h8,h6,h7,by omega,by omega,?_,?_⟩
  · unfold usable
    repeat' constructor
    all_goals omega
  intro x g
  unfold usable
  repeat' constructor
  all_goals omega
end E612.Delta
