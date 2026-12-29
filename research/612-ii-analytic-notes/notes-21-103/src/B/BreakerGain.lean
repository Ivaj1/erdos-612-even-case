import BreakerValue
namespace E612.Breaker
open Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def four (p q w m : Int) :=
  (q-w)-2*(q-p)≤m ∧
  68*(q-w)-187*(q-p)≤77*m ∧
  17*(q-w)-68*(q-p)≤22*m ∧
  578*(q-w)-3757*(q-p)≤858*m

theorem gainAux (s : Step r L x y z R p q w) (g : 28≤p+q+w)
    (hr : 300≤r) (k : height r x L) (u : 100*x≤1203*r) :
    four p q w (fare r x*(p+q+w-27)) := by
  have t:=s.left;have a:=s.last;have f:=s.triple;have h:=s.hw;have hp:=s.hp
  have d:=Hill.low s
  obtain ⟨i,j⟩:=tall k
  unfold one target at j
  unfold four fare
  split
  · have l : q=12 → w=1 → p≠15 := by
      intro c e m;subst q;subst w;subst p;omega
    by_cases v : q=12
    · by_cases b : w=1
      · have :=l v b;omega
      omega
    rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=13 ∨ 14≤q by omega)
      with et|et|et|et|et|et|et <;> omega
  by_cases v : 14≤q
  · have h1 : q=14 → w=1 → p≠13 := by
      intro c e m;subst q;subst w;subst p;omega
    by_cases b : q=14 ∧ w=1
    · have :=h1 b.1 b.2;omega
    omega
  by_cases e : q<w
  · rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega)
      with et|et|et|et|et|et|et <;> omega
  by_cases b : q≤9
  · exact False.elim (Quay.die s (by omega) b (by omega))
  have t0:=Lake.line s (by omega) (by omega) (by omega) (by decide : (1:Int)≤2) (by omega : 2*x≤15*r)
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl
  · omega
  · omega
  · omega
  by_cases k : w≤2 ∧ p≤16
  · rcases (show w=1 ∨ w=2 by omega) with rfl|rfl <;> omega
  omega

theorem gain (s : Step r L x y z R p q w) (g : 28≤p+q+w)
    (hr : 300≤r) (k : height r x L) (u : 100*x≤1203*r) :
    value r x L≤value r R z+6006*(fare r x*(p+q+w-27)) := by
  have :=s.left;have :=s.right;have c:=gainAux s g hr k u
  unfold four at c
  unfold value plane three two one;omega
end E612.Breaker
