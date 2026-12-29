import CoveTen
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem widen (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : r≤L)
    (j : p≤c) (k : c≤12) : (q-c)*x≤c*((2*q-27)*r+L+9-c) := by
  have t:=s.triple;have u:=s.left;have a:=s.first;have b:=s.hp
  have e : (q-p)*x≤p*((2*q-27)*r+9-p+L) := by
    have :=congrArg (fun z => p*z) t
    have :=congrArg (fun z => p*z) u
    grind
  have hr:=s.hr;have :=s.hx
  have l:=lowTotal s (by omega)
  have :=Int.mul_nonneg (by omega : 0≤2*q-28) (by omega : 0≤r)
  have :=Int.mul_nonneg (by omega : 0≤c-p) (show 0≤x+(2*q-27)*r+L+9-p-c by grind)
  grind

def lane (p q w : Int) := (p=7 ∧ q=16 ∧ w=2) ∨ (p=6 ∧ q=17 ∧ w=2) ∨
    (p=5 ∧ q=18 ∧ w=2)

theorem sparse (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : door r x L) (v : 2*q-p-w<19*(27-p-q-w))
    (d : 49*r+40<20*(x-L)) :
    50*(x+4*L)+55*(x-L)≤703*r-1900 ∨ lane p q w := by
  obtain ⟨h,hw,hx⟩:=slow s g i j v
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have t:=s.left;have hr:=s.hr;have hp:=s.hp;have hL:=h.1
  have e:=(lowTotal s (by omega)).1
  have m:=j.2.2
  have high : 4≤p := by
    by_cases c : 4≤p
    · exact c
    have :=(capR s g).2
    have :=Int.mul_le_mul_of_nonneg_right (by omega : p≤3) (by omega : 0≤r);omega
  unfold lane
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases c : p≤8
    · have :=widen s g hL c (by decide)
      have :=u 1 0 8 2 (by decide) (by decide) (by omega) (by omega);omega
    by_cases f : 10≤p
    · have :=u 1 4 18 2 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 21 29 276 2 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases c : p≤7
    · have :=widen s g hL c (by decide);omega
    have :=u 1 4 16 5 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases c : p≤6
    · have :=widen s g hL c (by decide);omega
    omega
  · by_cases c : p≤5
    · have :=widen s g hL c (by decide);omega
    omega
  · by_cases c : p≤4
    · have :=widen s g hL c (by decide);omega
    omega
  have :=widen s g hL (by omega : p≤4) (by decide);omega

end E612.Cove
