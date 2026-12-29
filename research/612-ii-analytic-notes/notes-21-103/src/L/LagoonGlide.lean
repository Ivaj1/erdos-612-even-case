import LagoonPlane
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

structure Glide (P : Account) (μ : Int → Int → Int) : Prop where
  run : ∀ {r x R L z h m:Int}, R≤x+m → 0≤h → m≤h → P r R z (h-m)≤P r x L h-μ r x*m

theorem fixed (k : Int) :
    Glide (fun _ _ _ h => 48*k*h) (fun _ _ => 48*k) := by
  constructor
  intro r x R L z h m d u v
  grind

theorem add {P : Account} {μ : Int → Int → Int}
    (j : Glide P μ) (k : Int) (g : 0≤k) (c : Int → Int) :
    Glide (fun r x L h => P r x L h+k*area (48*x-c r) h)
      (fun r x => μ r x + if c r<48*x then 48*k else 0) := by
  constructor
  intro r x R L z h m d u v
  have a:=j.run (r:=r) (z:=z) (L:=L) d u v
  have b:=stepArea (A:=48*x-c r) (B:=48*R-c r) u v (by omega)
  have :=Int.mul_le_mul_of_nonneg_left b g
  try dsimp only
  split <;> split at this <;> grind

theorem initial : Hinge plain 4896 credit (fun r x L =>48*slope r x L) := by
  refine ⟨clear,?_,?_⟩
  · intro r L x y z R p q w s d g t
    have :=price s g d; unfold due at this;grind
  intro r L x y z R p q w m h s d g e a b
  have ⟨v,u⟩:=bands s g d
  have :=s.right;have :=horizontal s d
  have :=shift (x:=x) (L:=L) (R:=R) (z:=z) s.hr s.hL (by omega) (by omega) (by omega) a b
  grind

theorem hinge {P : Account} {μ : Int → Int → Int} {T : Gate}
    (g : Glide P μ) (j : ∀ r x L, P r x L 0=0)
    (e : ∀ {r L x y z R p q w : Int}, Step r L x y z R p q w → L≤x → 2*x≤15*r →
    T r z → 576*(q-w)-b*(q-p)≤μ r x*(p+q+w-27)) :
    Hinge T b P (fun r x _=>μ r x) := by
  refine ⟨j,e,?_⟩
  intro r L x y z R p q w m h s d a e b c
  have :=s.right;have :=horizontal s d
  exact g.run (by omega) b c
end E612.Lagoon
