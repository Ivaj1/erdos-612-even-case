import WispFinal
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 13500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def ht (r x L : Int) := min (14*r) (max (x+14*L) (2*x+L-13*r))
def high (r L : Int) := max 0 (L-r)
def core (r x L : Int) := 67*(2*x+L+high r L)+24*(ht r x L-14*r)

theorem one (s : Step r L x y z R p q w) (u : p+q+w=28) :
    x≤13*r+13*L := by
  have :=s.start;unfold sector at this
  have i:=s.hw;have j:=s.hp;have a:=s.first;have t:=s.triple;have l:=s.left
  have h:=s.hr;have b:=s.hL
  apply Classical.byContradiction;intro v
  have c : 12≤q := by have :=Hill.low s;omega
  have : 13*r≤x := by omega
  have e : (q-p)*x≤p*((2*q-27)*r+9-p+L) := by
    have :=congrArg (fun u => p*u) l;have :=congrArg (fun u => p*u) t;grind
  have k : (2*q-27)*x≤(27-q)*((2*q-27)*r+q-18+L) := by
    have :=Int.mul_nonneg (show 0≤2*q-24 by omega) (show 0≤r by omega)
    have :=Int.mul_nonneg (show 0≤27-q-p by omega)
      (show 0≤x+(2*q-27)*r+9-(27-q)-p+L by grind)
    grind
  rcases (show q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 ∨ q=26 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem tollPaid (s : Step r L x y z R p q w) (u : 28≤p+q+w) :
    24*ht r x L ≤ 24*ht r R z + 67*slackT x L R z (p+q+w-27) := by
  obtain ⟨a,b⟩:=paidStep s u
  have :=s.hw;have :=s.right;have :=s.left
  have e : x≤13*r+13*L ∨ 29≤p+q+w := by
    by_cases c : 29≤p+q+w
    · exact Or.inr c
    exact Or.inl (one s (by omega))
  unfold ht;unfold rail slackT at *;omega
end E612.Spire
