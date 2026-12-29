import SpireCore
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem late (s : Step r L x y z R p q w) (u : 28≤p+q+w)
    (e : r<L) (v : 67*(24*(p+q+w-28)+3*(w-1))<336*(p-q)) :
    14*r≤R+14*z ∧ L-z≤24*(p+q+w-28)+3*(w-1) := by
  have hw:=s.hw
  have cut : (p=17 ∧ q=11 ∧ w=1) ∨ (p=15 ∧ q=12 ∧ w=1) ∨
      (p=14 ∧ q=12 ∧ w=2) ∨ (p=14 ∧ q=13 ∧ w=1) := by
    obtain ⟨b,h7,h8,h9,h10,h11,h12,h13⟩:=Hill.low s
    have d : 1272*(p+q+w-27)+672*q+537*w<10881 := by omega
    by_cases c : 14≤q
    · exfalso;omega
    by_cases c : q≤10
    · exfalso;rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 by omega) with rfl|rfl|rfl|rfl <;> omega
    have : p+q+w≤29 := by omega
    rcases (show q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl
    · have :=h11 rfl;have : w=1 := by omega
      exact Or.inl ⟨by omega,rfl,this⟩
    · have : p+w=16 := by omega
      rcases (show w=1 ∨ w=2 by omega) with rfl|rfl <;> omega
    have : p+w=15 := by omega
    omega
  have right:=s.right;have left:=s.left;have hr:=s.hr;have hR:=s.hR
  have a:=s.first;have b:=s.last;have f:=s.triple;have j:=s.start;unfold sector at j
  rcases cut with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
end E612.Spire
