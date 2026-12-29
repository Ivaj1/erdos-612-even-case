import SoundEscape
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def door (r x L : Int) :=
  2*x≤15*r ∧ x+3*r-6<14*L ∧ 48*r≤5*(x+4*L)

theorem latch (s : Step r L x y z R p q w) (a : L≤x) (i : 2*x≤15*r)
    (b : x+3*r-6<14*z) : 2≤w ∨ 16≤q := by
  have :=s.hw
  by_cases f : w=1
  · subst w
    have :=(Hill.low s).1;have :=s.last;have :=s.triple;have :=s.hr
    by_cases g : q≤15
    · have h : q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    omega
  omega

theorem lit (s : Step r L x y z R p q w) (j : door r x L)
    (a : L≤x) (v : p+q+w≤27) : 2≤w ∨ 16≤q := by
  have :=lowTotal s v;have :=s.left
  exact latch s a j.1 (by have :=j.2.1;omega)

theorem win (s : Step r L x y z R p q w) (a : L≤x)
    (i : 2*x≤15*r) (b : x+3*r-6<14*z) (g : 27≤p+q+w) :
    0≤8*(q-p)-2*(q-w)+Sea.charge r x*(p+q+w-27) := by
  by_cases t : r≤z
  · exact Sea.wins s a t i g
  have h :=latch s a i b
  have :=Hill.low s;have :=Lake.horizontal s a
  have hr:=s.hr;have :=s.hw;have hp:=s.hp
  have h0 := Lake.cliff s a
  by_cases c : 14≤q
  · unfold Sea.charge;(repeat' split) <;> omega
  by_cases c0 : q≤8
  · rcases (show q=7 ∨ q=8 by omega) with rfl|rfl <;> unfold Sea.charge <;> (repeat' split) <;> omega
  by_cases f : q<w
  · unfold Sea.charge;(repeat' split) <;> omega
  have gw : w≤q := by omega
  by_cases vv : q=9
  · subst q
    have :=flat s gw
    have :=Int.mul_nonneg (by omega : 0≤9-w) (by have :=s.hx;omega : 0≤x)
    have :=Int.mul_le_mul_of_nonneg_right i (by omega : 0≤p)
    have :=Int.mul_pos hp (by omega : 0<r)
    grind
  unfold Sea.charge
  split
  · rename_i h
    have g:=line s (by omega) (by omega) gw (by omega : (1:Int)≤7) h
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=2 <;> omega
  split
  · rename_i h
    have g:=line s (by omega) (by omega) gw (by omega : (1:Int)≤2) h
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=2 <;> omega
  have g:=line s (by omega) (by omega) gw (by omega : (1:Int)≤2) i
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=2 <;> omega

end E612.Cove
