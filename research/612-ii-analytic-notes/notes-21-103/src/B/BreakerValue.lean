import ShoalRelay
namespace E612.Breaker
open Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def plane (x L : Int) := 6006*x+12012*L
def three (r x L : Int) := 5304*x+14586*L-702*(r+8)
def two (r x L : Int) := 4641*x+18564*L-1365*(r+8)
def one (r x L : Int) := 4046*x+26299*L-1960*(r+8)

def value (r x L : Int) := min (plane x L) (min (three r x L) (min (two r x L) (one r x L)))
def target (r : Int) := 2002*(35*r-100)
def height (r x L : Int) := target r≤value r x L

theorem tall (u : height r x L) : 35*r-100≤3*(x+2*L) ∧ target r≤one r x L := by
  unfold height value plane at u;unfold target at *;omega

def fare (r x : Int) := if 15*r<2*x then (17:Int) else 8
def amount (r x h : Int) := 96*h+9*fee (90*r) x h
def buffered (r x L h : Int) :=
  100*(x+h)≤1203*r ∧ 12*target r+6006*amount r x h≤12*value r x L

theorem view (o : 0≤h) (t : buffered r x L h) : 100*x≤1203*r ∧ height r x L := by
  unfold buffered amount fee at t;unfold height;omega

theorem bare (r x L : Int) : buffered r x L 0 ↔ 100*x≤1203*r ∧ height r x L := by
  unfold buffered amount fee height;omega

theorem paid (i : 0≤h) (j : m≤h) (l : R≤x+m) :
    amount r R (h-m)≤amount r x h-12*(fare r x*m) := by
  have t:=Lake.shift i j l (90*r)
  unfold fare amount
  split <;> split at t <;> omega
end E612.Breaker
