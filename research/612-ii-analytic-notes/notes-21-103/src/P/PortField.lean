import PortPrice
import BasinCover
namespace E612.Port
open Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def rail (r A B : Int) := min (14*r+44) (A+14*B)
def slackT (x L R z m : Int) := 2*R+z+25*m-2*x-L

def exception (p q w : Int) := (p=16 ∧ q=11 ∧ w=2) ∨ (p=17 ∧ q=11 ∧ w=1) ∨ (p=13 ∧ q=12 ∧ w=3) ∨ (p=14 ∧ q=12 ∧ w=2) ∨
      (p=15 ∧ q=12 ∧ w=1) ∨ (p=13 ∧ q=13 ∧ w=2) ∨ (p=14 ∧ q=13 ∧ w=1)
theorem small (s : Step r L x y z R p q w) (g : 28≤p+q+w)
    (v : ¬24*(q-w+14*(p-q))≤67*(24*(p+q+w-28)+3*(w-1))) : exception p q w := by
    have :=s.hw
    have : 1272*(p+q+w-27)+648*q+561*w<10881 := by omega
    obtain ⟨b,h7,h8,h9,h10,h11,h12,h13⟩:=Hill.low s
    by_cases c : 14≤q
    · exfalso;omega
    by_cases c : q≤10
    · exfalso;rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 by omega) with rfl|rfl|rfl|rfl <;> omega
    rcases (show q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl
    · have :=h11 rfl;have : p+w=18 := by omega
      rcases (show w=1 ∨ w=2 by omega) with rfl|rfl <;> simp [exception] <;> omega
    · have : p+w=16 := by omega
      rcases (show w=1 ∨ w=2 ∨ w=3 by omega) with rfl|rfl|rfl <;> simp [exception] <;> omega
    · have : p+w=15 := by omega
      rcases (show w=1 ∨ w=2 by omega) with rfl|rfl <;> simp [exception] <;> omega

theorem cap (s : Step r L x y z R p q w) (o : exception p q w) :
    24*(14*r+44)≤24*(R+14*z)+67*slackT x L R z (p+q+w-27) := by
  have t:=s.left;have e:=s.right;have f:=s.hw;have i:=s.hz;have hr:=s.hr;have j:=s.hx
  have :=s.start.1
  unfold slackT;unfold exception at o
  have :=s.first;have :=s.triple
  rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem paidStep (s : Step r L x y z R p q w) (g : 28≤p+q+w) :
    0≤slackT x L R z (p+q+w-27) ∧
    24*rail r x L≤24*rail r R z+67*slackT x L R z (p+q+w-27) := by
  have t:=s.left;have e:=s.right;have f:=s.hw
  have h : slackT x L R z (p+q+w-27)=24*(p+q+w-28)+3*(w-1) := by unfold slackT;omega
  refine ⟨by omega,?_⟩
  have b : rail r x L ≤ 14*r+44 := by unfold rail;omega
  have a : rail r x L ≤ x+14*L := by unfold rail;omega
  by_cases k : 14*r+44≤R+14*z
  · rw [show rail r R z=14*r+44 by unfold rail;omega];omega
  rw [show rail r R z=R+14*z by unfold rail;omega]
  by_cases v : 24*(q-w+14*(p-q))≤67*(24*(p+q+w-28)+3*(w-1))
  · omega
  have :=cap s (small s g v);omega
end E612.Port
