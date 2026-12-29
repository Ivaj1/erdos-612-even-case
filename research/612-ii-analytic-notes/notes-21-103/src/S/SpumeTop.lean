import BreakerResult
namespace E612.Spume
open Shoal Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def fifth (r x L : Int) := 6006*(11*x+13*L-26*r)
def raised (r x L : Int) := max (10*value r x L) (fifth r x L)
def strong (r x L t : Int) := 5005*t≤raised r x L
def cost (r x : Int) := if 6*r<x then (16:Int) else 5
def debit5 (r x h : Int) := 60*h+11*fee (72*r) x h
def core (r x L t h : Int) :=
     10*(x+h)≤121*r ∧ 5005*t+5005*debit5 r x h≤raised r x L

theorem view5 (o : 0≤h) (t0 : core r x L t h) : 10*x≤121*r ∧ strong r x L t := by
  unfold core debit5 fee at t0;unfold strong;omega

theorem zero5 (r x L t : Int) : core r x L t 0 ↔ 10*x≤121*r ∧ strong r x L t := by
  unfold core debit5 fee strong;omega

theorem shift5 (i : 0≤h) (j : m≤h) (l : R≤x+m) :
    debit5 r R (h-m)≤debit5 r x h-12*(cost r x*m) := by
  have t:=Lake.shift i j l (72*r)
  unfold cost debit5
  split <;> split at t <;> omega

theorem passive (hr : 300≤r) (g : 126*r-348≤t) (u : strong r x L t)
    (b : 10*x≤121*r) (d : 1≤L) (a : L≤x)
    (z : 21*r≤2*x → Basin.front r (2*x+L)≤13*L) :
    raised r x L=10*value r x L := by
  have l : 10*value r x L<fifth r x L → 21*r≤2*x := by
    unfold strong raised value plane Breaker.three Breaker.two Breaker.one fifth at *
    omega
  by_cases k : 10*value r x L<fifth r x L
  · have :=l k
    have :=z this
    unfold Basin.front at this
    unfold value plane Breaker.three Breaker.two Breaker.one fifth at k
    omega
  exact Int.max_eq_left (by omega)

theorem large (hr : 300≤r) (g : 126*r-348≤t) (u : strong r x L t)
    (id : raised r x L=10*value r x L) :
    126*r-348≤12*(x+2*L) ∧ t≤12*(x+2*L) := by
  unfold strong at u;rw [id] at u;unfold value plane at u;omega
end E612.Spume
