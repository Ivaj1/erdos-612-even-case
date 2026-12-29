import CoveDoor
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem coreSlow (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : 2*x≤15*r ∧ 48*r≤5*(x+4*L)) (e : 2≤w ∨ 16≤q) (v : 2*q-p-w<19*(27-p-q-w)) :
    Sea.wide r x L ∧ 2≤w ∧ x≤5*r := by
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have t:=s.left;have hr:=s.hr;have hp:=s.hp;have hw:=s.hw
  have d:=(lowTotal s (by omega)).1
  have xx : x≤5*r := by
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with rfl|rfl|rfl|rfl|rfl|f
    · have :=u 1 0 10 2 (by decide) (by decide) (by omega) (by omega);omega
    · have :=u 1 0 8 5 (by decide) (by decide) (by omega) (by omega);omega
    · by_cases c : 2≤w
      · have :=u 1 0 7 7 (by decide) (by decide) (by omega) (by omega);omega
      have :=u 1 4 12 7 (by decide) (by decide) (by omega) (by omega);omega
    · have :=u 1 0 7 9 (by decide) (by decide) (by omega) (by omega)
      by_cases c : 2≤w
      · have :=u 1 0 6 9 (by decide) (by decide) (by omega) (by omega);omega
      have :=u 1 4 11 9 (by decide) (by decide) (by omega) (by omega);omega
    · have :=u 1 0 6 11 (by decide) (by decide) (by omega) (by omega);omega
    have :=(capR s g).2
    have :=Int.mul_le_mul_of_nonneg_right (by omega : p≤5) (by omega : 0≤r);omega
  have :=two s g (by omega)
  unfold Sea.wide;omega

theorem slow (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : door r x L) (v : 2*q-p-w<19*(27-p-q-w)) :
    Sea.wide r x L ∧ 2≤w ∧ x≤5*r :=
  coreSlow s g i ⟨j.1,j.2.2⟩ (lit s j i (by omega)) v

theorem fast (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : door r x L) (v : 19*(27-p-q-w)≤2*q-p-w) :
    11*(27-p-q-w)≤4*(q-p)-(q-w) := by
  have :=s.hp;have :=s.hw;have :=lit s j i (by omega)
  have :=lowTotal s (by omega)
  omega

theorem price (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : door r x L) : 9*(27-p-q-w)≤4*(q-p)-(q-w) := by
  by_cases f : 19*(27-p-q-w)≤2*q-p-w
  · have :=fast s g i j f;omega
  obtain ⟨k,c,_⟩:=slow s g i j (by omega)
  have hp:=s.hp;have :=s.hr;have :=(lowTotal s (by omega)).1
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have :=s.left
  have :=Sea.seven s g i k
  unfold door at j
  by_cases f0 : q=14
  · subst q
    by_cases h : p≥10
    · have :=u 1 4 18 2 (by decide) (by decide) (by omega) (by omega);omega
    by_cases b : p+w≤11
    · by_cases h : p≤5
      · have :=u 1 0 5 3 (by decide) (by decide) (by omega) (by omega);omega
      have :=u 1 4 26 3 (by decide) (by decide) (by omega) (by omega);omega
    omega
  by_cases b0 : q=15
  · subst q
    by_cases d : p+w≤9 ∧ 6≤p
    · have :=u 1 4 18 6 (by decide) (by decide) (by omega) (by omega);omega
    by_cases h : 8≤p ∧ p+w≤10
    · have :=u 1 4 16 5 (by decide) (by decide) (by omega) (by omega);omega
    omega
  by_cases h : q=16 ∧ p+w≤8 ∧ 6≤p
  · obtain ⟨rfl,_⟩:=h
    have :=u 1 4 14 8 (by decide) (by decide) (by omega) (by omega);omega
  by_cases a0 : q=16 <;> first | omega | by_cases l : q=17 <;> omega
end E612.Cove
