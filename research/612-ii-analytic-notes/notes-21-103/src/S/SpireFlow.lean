import SpireCeil
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem tilt (s : Step r L x y z R p q w) (a : L≤x) (hr : 80≤r) (g : 28≤p+q+w)
    (u : adjust r R z<adjust r x L) :
    2945*(48*(Basin.paid r R z-Basin.paid r x L)+7*(Basin.mask r R z-Basin.mask r x L))+
      28*(adjust r x L-adjust r R z) ≤ 2945*28*(13*(q-p)-2*(q-w)+37*(p+q+w-27)) := by
  have d:=ample s u
  by_cases ne : p≤q
  · have :=leftGain s a g ne
    rcases d with d|d|d <;> omega
  have i : w<q := by omega
  have b : Basin.paid r R z-Basin.paid r x L ≤ 0 := by
    have :=s.left;have :=s.right;unfold Basin.paid;omega
  have c : Basin.mask r R z-Basin.mask r x L≤max 0 (15*(q-p)+(q-w)) := by
    have :=Basin.spread s;omega
  have v : ¬ (p=14 ∧ q=13 ∧ w=1) := by
    rintro ⟨rfl,rfl,rfl⟩
    have :=kept s;omega
  by_cases j : R≤9*r
  · have :=capGain s hr g (by omega) i j v;omega
  have hw:=s.hw
  have e : 0<q-w+6*(q-p) := by omega
  have y0 : 8*(q-w+6*(q-p))+3*max 0 (15*(q-p)+(q-w))≤12*(13*(q-p)-2*(q-w)+37*(p+q+w-27)) := by
    by_cases h : q≤12
    · have h0:=Hill.low s
      rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    by_cases h0 : q=13 <;> omega
  have l : adjust r x L-adjust r R z≤1860*(q-w+6*(q-p)) := by omega
  omega
end E612.Spire
