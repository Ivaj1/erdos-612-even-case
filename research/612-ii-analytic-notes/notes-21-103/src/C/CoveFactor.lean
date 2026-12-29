import CoveHigh
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def firstCap (r x L : Int) := max 0 (x+3*r-6-14*L)
def nextCap (r x L : Int) := max 0 (x+r-2-13*L)
def score (r x L : Int) := 14*(x+4*L)-firstCap r x L-nextCap r x L
def live (r x L h : Int) :=
     2*(x+h)≤15*r ∧ 672*r≤5*(score r x L-154*h)

theorem facts (i : 0≤h) (j : live r x L h) :
    2*(x+h)≤15*r ∧ 48*r≤5*(x+4*L-11*h) ∧
    672*r≤5*(13*x+70*L-3*r+6-154*h) := by
  unfold live score firstCap nextCap at j;omega

theorem paidOne (s : Step r L x y z R p q w) (i : live r x L h)
    (b : 28≤p+q+w) (d : p+q+w-27≤h) : 14≤q ∨ 2≤w := by
  have :=facts (by omega) i;have :=s.hw;have :=s.left
  have :=s.triple;have :=s.hr;have :=s.last
  by_cases c : 2≤w ∨ 14≤q
  · omega
  have : w=1 := by omega
  subst w
  have :=(Hill.low s).1
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem moveCost (s : Step r L x y z R p q w) (a : L≤x)
    (i : live r x L h) (b : 28≤p+q+w) (d : p+q+w-27≤h) :
    score r x L≤score r R z+154*(p+q+w-27) := by
  have e:=paidOne s i b d
  have :=facts (by omega) i
  have :=s.hr;have :=s.hw;have :=s.hp
  have :=low s;have :=s.left;have :=s.right
  have f : 14*(4*(q-p)-(q-w))+154*(p+q+w-27)≥
      max 0 (w-q+14*(p-q))+max 0 (w-q+13*(p-q)) := by
    by_cases c : 14≤q
    · omega
    by_cases l : q≤8
    · rcases (show q=7 ∨ q=8 by omega) with rfl|rfl <;> omega
    by_cases f : q<w
    · omega
    by_cases z : q=9
    · subst q
      have :=flat s (by omega)
      have :=Int.mul_nonneg (by omega : 0≤9-w) (by have :=s.hx;omega : 0≤x)
      have :=Int.mul_le_mul_of_nonneg_right (by omega : 2*x≤15*r) (by omega : 0≤p)
      have :=Int.mul_pos s.hp (by omega : 0<r)
      grind
    have :=line s (by omega) (by omega) (by omega) (by omega : (1:Int)≤2) (by omega : 2*x≤15*r)
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;>
      first | omega | by_cases j : w=2 <;> omega
  unfold score firstCap nextCap
  omega

end E612.Cove
