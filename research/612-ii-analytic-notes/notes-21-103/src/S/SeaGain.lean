import SeaBreak
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def charge (r x : Int) : Int := if 7*x≤15*r then 12 else if 2*x≤13*r then 15 else 22

theorem keepTwo (s : Step r L x y z R p q w) (a : r≤z) (b : 2*x≤15*r) :
    2≤w ∨ 19≤q := by
  have :=s.hw
  by_cases f : w=1
  · subst w
    have :=(Hill.low s).1;have :=s.last;have :=s.triple;have :=s.hr
    have :=Int.mul_nonneg (by omega : 0≤q-1) (by omega : 0≤z-r)
    by_cases g : q≤18
    · have :=Int.mul_nonneg (by omega : 0≤18-q) (by omega : 0≤r);grind
    omega
  omega

theorem wins (s : Step r L x y z R p q w) (a : L≤x) (z0 : r≤z) (x0 : 2*x≤15*r)
    (u : 27≤p+q+w) : 0≤8*(q-p)-2*(q-w)+charge r x*(p+q+w-27) := by
  have :=Hill.low s;have := horizontal s a;have := keepTwo s z0 x0
  have hr:=s.hr;have :=s.hw;have hp:=s.hp
  have h0 := cliff s a
  by_cases b : 14≤q
  · unfold charge;(repeat' split) <;> omega
  by_cases c : q≤8
  · rcases (show q=7 ∨ q=8 by omega) with rfl|rfl <;> unfold charge <;> (repeat' split) <;> omega
  by_cases f : q<w
  · unfold charge;(repeat' split) <;> omega
  have gw : w≤q := by omega
  by_cases v : q=9
  · subst q
    have :=flat s gw
    have :=Int.mul_nonneg (by omega : 0≤9-w) (by have :=s.hx;omega : 0≤x)
    have :=Int.mul_le_mul_of_nonneg_left x0 (by omega : 0≤p)
    have :=Int.mul_pos hp (by omega : 0<r)
    grind
  unfold charge
  split
  · rename_i h
    have g:=line s (by omega) (by omega) gw (by omega : (1:Int)≤7) h
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=2 <;> omega
  split
  · rename_i h
    have t:=line s (by omega) (by omega) gw (by omega : (1:Int)≤2) h
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=2 <;> omega
  have t:=line s (by omega) (by omega) gw (by omega : (1:Int)≤2) x0
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=2 <;> omega
end E612.Sea
