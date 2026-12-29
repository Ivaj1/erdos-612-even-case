import QuayGain
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem plain (j : zone r x L) : 232*r≤25*(x+5*L) := by
  unfold zone coin cut at j;omega
theorem cap (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L) (g : p+q+w≤26) :
    232*(q-p-w)<25*(p+5*w)*(2*q-27) ∧
    232*(q-p-w)<150*p*(2*q-27) ∧
    (∀ c d : Int, 1≤c → d*r<c*x → d*(q-p-w)<c*p*(2*q-27)) := by
  obtain ⟨_,f,h,k,_⟩:=upperClip s g
  have hp:=s.hp;have hw:=s.hw;have hr:=s.hr;have t:=s.left;have l:=lowTotal s (by omega)
  have :=Int.mul_le_mul_of_nonneg_left (plain i) (Int.le_of_lt f)
  have :=Int.mul_nonneg (Int.le_of_lt f) (by omega : 0≤z-L)
  have :=Int.mul_nonneg (Int.le_of_lt f) (by omega : 0≤x-L)
  have :=Int.mul_pos (by omega : 0<p+5*w) (by omega : 0<q-9)
  have :=Int.mul_pos hp (by omega : 0<q-9)
  refine ⟨?_,?_,?_⟩
  · apply Int.lt_of_mul_lt_mul_right _ (by omega : 0≤r);grind
  · apply Int.lt_of_mul_lt_mul_right _ (by omega : 0≤r);grind
  intro c d h0 h1
  have :=Int.mul_lt_mul_of_pos_left h1 f
  have :=Int.mul_le_mul_of_nonneg_left h (by omega : 0≤c)
  have :=Int.mul_pos (Int.mul_pos (by omega : 0<c) hp) (by omega : 0<q-9)
  apply Int.lt_of_mul_lt_mul_right _ (by omega : 0≤r);grind

def short (p q w : Int) := p=10 ∧ q=14 ∧ w=2

theorem limits (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L) (g : p+q+w≤26) :
    11*(27-p-q-w)≤2*(2*q-p-w) ∧
    (11*(27-p-q-w)≤5*(q-p)-(q-w) ∨ short p q w) ∧
    (w=1 → 15≤q) := by
  obtain ⟨d,f,_⟩:=cap s a i g
  have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  unfold short
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | omega | by_cases j : w=1 <;> first | omega | by_cases m : w=2 <;> omega

theorem large (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L) (g : p+q+w≤26) :
    (short p q w → x≤5*r) ∧ (13*r<2*x → 19*(27-p-q-w)≤2*q-p-w) ∧
    (7*r<x → ¬(p=9 ∧ q=15 ∧ w=2)) := by
  obtain ⟨d,f,u⟩:=cap s a i g
  have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  refine ⟨?_,?_,?_⟩
  · intro j;obtain ⟨rfl,rfl,rfl⟩:=j
    by_cases h : x≤5*r
    · exact h
    have :=u 1 5 (by decide) (by omega);omega
  · intro j;have :=u 2 13 (by decide) j
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro j;have :=u 1 7 (by decide) (by omega)
  rintro ⟨rfl,rfl,rfl⟩;omega
end E612.Quay
