import ShoalSpan
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem absoluteCost (t : Below r A B X Y M N h) :
    0≤N ∧ 0≤M+N := by
  induction t <;> omega

theorem floorDebit (hr : 16≤r) (g : 1≤x) (i : 0≤h) :
    1248*(x+2*r)*h+624*(h*h)≤debit r x h := by
  have t : 0≤bandSum r x h := by unfold bandSum fee;omega
  have :=Int.mul_nonneg (by omega : 0≤r) t
  unfold debit;grind

theorem rise (t : Below r A B X Y (-k) N 0)
    (hr : 16≤r) (g : 1≤X) (i : 0≤k) :
    potential r A B+104*(X+2*r)*k+52*k*k+52*(2*N-k)≤potential r X Y := by
  have u:=hold t
  have e : debit r A 0=0 := by simp [debit,bandSum,fee]
  unfold account at u
  rw [e,show 0- -k=k by omega] at u
  have :=floorDebit hr g i;grind

def balance (r x L b : Int) := potential r x L+104*r*(b+r)

theorem growing (s : Stage r A B C D p q w k N) (b : Int) :
    balance r A B b≤balance r C D (b-2*k) := by
  have t:=Lake.first s
  have f:=Lake.paid s
  have :=Lake.order s
  have g : 1≤C := by omega
  have :=absoluteCost f
  have :=rise f (by omega) g s.debit
  have :=Int.mul_nonneg (by omega : 0≤C) s.debit
  have :=sqr k
  unfold balance;grind
end E612.Shoal
