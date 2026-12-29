import CoveEnd
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def cut (r x L : Int) := max 0 (x+3*r+8-14*L)
def coin (r x L : Int) := 41*(x+5*L)-3*cut r x L
def zone (r x L : Int) := 16≤r ∧ 2*x≤15*r ∧ 9512*r≤25*coin r x L
def rate (r x : Int) : Int := if x≤5*r then 328 else if 2*x≤13*r then 451 else if x≤7*r then 697 else 703
def levy (r x h : Int) := 12*328*h+123*fee (60*r) x h+246*fee (78*r) x h+6*fee (84*r) x h
def credit (r x L h : Int) := 12*coin r x L-levy r x h
def keep (r x L h : Int) := 16≤r ∧ 2*(x+h)≤15*r ∧ 12*9512*r≤25*credit r x L h

theorem shift (i : 0≤h) (j : m≤h) (l : R≤x+m) (hr : 16≤r) :
    levy r R (h-m)≤levy r x h-12*(rate r x*m) := by
  have :=Lake.shift i j l (60*r)
  have :=Lake.shift i j l (78*r)
  have :=Lake.shift i j l (84*r)
  unfold levy rate;(repeat' split) <;> omega

theorem init (r x L : Int) : keep r x L 0 ↔ zone r x L := by
  simp [keep,zone,credit,levy,fee];omega

theorem less (i : 0≤h) (j : h≤k) : levy r x h≤levy r x k := by unfold levy fee;omega

theorem size (i : 0≤h) (g : keep r x L h) :
    zone r x L ∧ 2*(x+h)≤15*r ∧ 232*r≤25*(x+5*L-8*h) := by
  have : 12*328*h≤levy r x h := by unfold levy fee;omega
  unfold keep credit at g;unfold zone
  have : coin r x L≤41*(x+5*L) := by unfold coin cut;omega
  omega

theorem lowRight (s : Step r L x y z R p q w) (i : 0≤h)
    (g : keep r x L h) (e : p+q+w-27≤h) (b : 2*x≤13*r) :
    14≤q ∨ 2≤w := by
  have :=size i g;have :=s.hw;have :=s.left
  have :=s.triple;have :=s.hr;have :=s.last
  by_cases c : 2≤w ∨ 14≤q
  · omega
  have : w=1 := by omega
  subst w
  have :=(Hill.low s).1
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
end E612.Quay
