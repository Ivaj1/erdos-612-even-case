import SpirePack
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem leftGain (s : Step r L x y z R p q w) (a : L≤x) (g : 28≤p+q+w)
    (lo : p≤q) :
    48*(Basin.paid r R z-Basin.paid r x L)+7*(Basin.mask r R z-Basin.mask r x L)+
    28*(q-w)+14*max 0 (12*(q-p)-(q-w)) ≤
    28*(13*(q-p)-2*(q-w)+37*(p+q+w-27)) ∧
    3*(48*(Basin.paid r R z-Basin.paid r x L)+7*(Basin.mask r R z-Basin.mask r x L))+
    56*(q-w+6*(q-p)) ≤ 84*(13*(q-p)-2*(q-w)+37*(p+q+w-27)) := by
  have b : Basin.paid r R z-Basin.paid r x L ≤ max 0 (w-p) := by
    have :=s.left;have :=s.right;unfold Basin.paid;omega
  have c:=Basin.spread s
  have :=s.hp;have :=s.hw;have lo0:=(Hill.low s).1;have h:=horizontal s a
  by_cases i : q≤w <;> omega

theorem capGain (s : Step r L x y z R p q w) (hr : 80≤r) (g : 28≤p+q+w)
    (f : q<p) (i : w<q) (j : R≤9*r)
    (v : ¬ (p=14 ∧ q=13 ∧ w=1)) :
    4*(q-w)+max 0 (15*(q-p)+(q-w))≤4*(13*(q-p)-2*(q-w)+37*(p+q+w-27)) := by
  have r0:=s.right;have hw:=s.hw
  by_cases d : 14≤q
  · omega
  obtain ⟨_,h7,h8,h9,h10,h11,h12,h13⟩:=Hill.low s
  by_cases l : q≤9
  · rcases (show q=7 ∨ q=8 ∨ q=9 by omega) with rfl|rfl|rfl <;> omega
  have k:=Lake.line s (by omega) (by omega) (by omega) (c:=4) (d:=37) (by omega) (by omega)
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl
  · omega
  · omega
  · by_cases j0 : 17≤p
    · omega
    rcases (show p=13 ∨ p=14 ∨ p=15 ∨ p=16 by omega) with rfl|rfl|rfl|rfl <;> omega
  omega
end E612.Spire
