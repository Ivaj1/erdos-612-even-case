import LagoonAllowance
namespace E612.Crest
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def H (r x L : Int) := 576*x+g7 r L
def zone (r x L : Int) := 2*x≤15*r ∧ 8064*r≤H r x L

theorem limits (r x L : Int) : H r x L≤576*x+1152*L+3708*r ∧
    H r x L≤576*x+1584*L+2700*r ∧ H r x L≤576*x+2304*L+1620*r := by
  unfold H g7 g6 g5 g4 clip curve6 curve5 curve4 Lagoon.line
  omega

theorem keep (s : Stage r A B C D p q w k N) (g : zone r A B) :
    zone r C D ∧ H r A B+2016*k≤H r C D := by
  have t:=Lake.first s
  have v:=Lagoon.estimate (by omega) (Lake.paid s) g.1
  have :=Lake.order s
  unfold zone H at *;omega

theorem total (s : Step r L x y z R p q w) (v : p+q+w≤26) (a : L≤x) (g : zone r x L) : 5*r<x+z := by
  have :=(limits r x L).1
  have :=g.2;have :=s.hr;have :=s.hx;have :=s.hz
  have :=lowTotal s (by omega)
  have :=s.left
  omega

theorem fast (s : Step r L x y z R p q w) (v : p+q+w≤26) (a : L≤x)
    (g : zone r x L) :
    10*(27-p-q-w)≤2*q-p-w ∧
    (2*q-p-w<19*(27-p-q-w) →
      (q=14 ∧ p+w=12) ∨ (15≤q ∧ q≤19 ∧ p+w=25-q)) := by
  have f:=total s v a g
  have :=s.hr;have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  have b : 5*(q-p-w)<(p+w)*(2*q-27) := by
    obtain ⟨_,i,_,_,l⟩:=upperClip s v
    have d:=l 1 1 (p+w) (q-p-w) (by omega) (by omega) (by omega) (by omega)
    have h:=Int.mul_lt_mul_of_pos_left f i
    have :=Int.mul_nonneg (by omega : 0≤p+w) (by omega : 0≤q-9)
    apply Int.lt_of_mul_lt_mul_right _ (by omega : 0≤r);grind
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with
    rfl|rfl|rfl|rfl|rfl|l
  all_goals first | omega | skip
  have e : 6≤p+w := by
    by_cases u : p+w≤5
    · have :=Int.mul_nonneg (by omega : 0≤5-p-w) (by omega : 0≤2*q-27);grind
    omega
  omega
end E612.Crest
