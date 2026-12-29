import LagoonMin
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}


def line (b c : Int) : Curve := fun r L => b*L+c*r
def plane (b c : Int) (P : Account) : Account := fun r x L h => 576*x+b*L+c*r-P r x L h

structure Hinge (T : Gate) (b : Int) (P : Account) (μ₀ : Int → Int → Int → Int) : Prop where
  zero : ∀ r x L, P r x L 0=0
  localRate : ∀ {r L x y z R p q w : Int}, Step r L x y z R p q w → L≤x → 2*x≤15*r →
    T r z → 576*(q-w)-b*(q-p)≤μ₀ r x L*(p+q+w-27)
  slide : ∀ {r L x y z R p q w m h : Int}, Step r L x y z R p q w → L≤x → 2*x≤15*r →
    p+q+w-27≤m → 0≤h → m≤h → P r R z (h-m)≤P r x L h-μ₀ r x L*m

theorem payPlane {T : Gate} {P : Account} {μ₀ : Int → Int → Int → Int}
    (d : Hinge T b P μ₀) (c : Int) : Safe T (plane b c P) (line b c) := by
  constructor
  · intro r x L;unfold line plane;rw [d.zero];grind
  · intro r L x y z R p q w h s a g t u v
    have :=d.localRate s a g t
    have :=d.slide s a g (Int.le_refl _) u v
    have :=s.right;have :=congrArg (fun u=>b*u) s.left
    unfold plane;grind
  intro r L x y z R p q w v k s a g t e u l
  have b1:=d.localRate s a g t
  have b2:=d.slide s a g (h:=0) (m:=k-v) (by omega) (by omega) (by omega)
  rw [d.zero,show 0-(k-v)=v-k by omega] at b2
  rw [show p+q+w-27= -v by omega] at b1
  have :=Int.mul_le_mul_of_nonneg_right b1 (show 0≤v-k by omega)
  have :=Int.mul_le_mul_of_nonneg_right b2 (show 0≤v by omega)
  have :=congrArg (fun u=>v*u) s.right
  have :=congrArg (fun u=>v*b*u) s.left
  unfold plane line;grind

theorem areaMono (h0 : 0≤h) (v : A≤B) : area A h≤area B h := by unfold area;omega
theorem areaBounds (h0 : 0≤h) (A : Int) : 0≤area A h ∧ area A h≤48*h := by unfold area;omega
end E612.Lagoon
