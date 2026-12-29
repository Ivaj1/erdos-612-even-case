import QuayBase
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem die (s : Step r L x y z R p q w) (i : 2*x≤15*r) (d : q≤9) (j : w≤q) : False := by
  have t:=flat s j;have hr:=s.hr;have hq:=s.hq
  have l : (27-2*q)*r+q-9≤x := by
    apply Int.le_of_mul_le_mul_left _ s.hp
    have :=Int.mul_nonneg (by omega : 0≤q-w) (Int.le_of_lt s.hx)
    grind
  have :=Int.mul_nonneg (by omega : 0≤9-q) (by omega : 0≤2*r-1)
  grind

theorem prices (s : Step r L x y z R p q w) (i : 0≤h) (g : keep r x L h)
    (e : p+q+w-27≤h) (b : 28≤p+q+w) :
    (x≤5*r ∧ p=14 ∧ q=13 ∧ w=2) ∨
    41*(5*(q-p)-(q-w))+rate r x*(p+q+w-27)≥3*max 0 (w-q+14*(p-q)) := by
  have :=Hill.low s;have hp:=s.hp;have :=s.hw;have :=s.hr
  have l:=size i g
  have r1:=lowRight s i g e
  have h1 : 328≤rate r x := by unfold rate;(repeat' split) <;> omega
  have :=Int.mul_le_mul_of_nonneg_right h1 (by omega : 0≤p+q+w-27)
  by_cases a : 14≤q
  · omega
  by_cases v0 : q<w
  · rcases (show q=7 ∨ q=8 ∨ q=9 ∨ 10≤q by omega) with rfl|rfl|rfl|k <;> omega
  by_cases z : q≤9
  · exact False.elim (die s (by omega) z (by omega))
  have cases : q=10 ∨ q=11 ∨ q=12 ∨ q=13 := by omega
  unfold rate
  split
  · rename_i h
    have :=line s (by omega) (by omega) (by omega) (by omega : (1:Int)≤1) (by omega : 1*x≤5*r)
    rcases cases with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=2 <;> omega
  split
  · rename_i h
    have :=line s (by omega) (by omega) (by omega) (by omega : (1:Int)≤2) h
    rcases cases with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=2 <;> omega
  split
  · rename_i h
    have :=line s (by omega) (by omega) (by omega) (by omega : (1:Int)≤1) (by omega : 1*x≤7*r)
    rcases cases with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=1 <;> omega
  have :=line s (by omega) (by omega) (by omega) (by omega : (1:Int)≤2) (by omega : 2*x≤15*r)
  rcases cases with rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=1 <;> omega

theorem gain (s : Step r L x y z R p q w) (i : 0≤h) (g : keep r x L h)
    (e : p+q+w-27≤h) (b : 28≤p+q+w) :
    coin r x L≤coin r R z+rate r x*(p+q+w-27) := by
  have :=s.left;have :=s.right;have :=s.hr;have :=size i g
  rcases prices s i g e b with ⟨_,rfl,rfl,rfl⟩|u
  · unfold coin cut rate
    rw [ite_eq_left (by omega : x≤5*r)];omega
  unfold coin cut;omega
end E612.Quay
