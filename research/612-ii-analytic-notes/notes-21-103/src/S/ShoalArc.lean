import ShoalGrow
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def gate (r a c : Int) := 26*(a*(r-1)+c*(2*r-3))*(a*(r-1)+c*(2*r-3))
def safe (r a c x L b : Int) := gate r a c≤c*c*balance r x L b

theorem innerForm (hr : 16≤r) (g : 1≤x) (i : 2*x≤15*r) :
    potential r x L=104*(x+2*r)*L := by
  have :=Int.mul_nonneg (by omega : 0≤15*r-2*x) (by omega : 0≤27*r+2*x)
  unfold potential;rw [Int.max_eq_left (by grind : (2*x+6*r)*(2*x+6*r)-441*r*r≤0)];omega

theorem safeDebt (f : safe r a c x L b) (l : 1≤c)
    (hr : 16≤r) (g : 1≤x) (h : 1≤L) (i : 2*x≤15*r)
    (u : c*(x+L+3)≤a*(r-1)) :
    4*r*(x-L)+(x-L)*(x-L)≤4*r*b ∧ x-L≤b := by
  have t : 0≤c*(x+L+2*r) := Int.mul_nonneg (by omega) (by omega)
  have e : c*(x+L+2*r)≤a*(r-1)+c*(2*r-3) := by grind
  have :=Int.mul_nonneg (Int.sub_nonneg.mpr e)
      (by omega : 0≤a*(r-1)+c*(2*r-3)+c*(x+L+2*r))
  unfold safe gate balance at f
  rw [innerForm hr g i] at f
  have d : 4*r*(x-L)+(x-L)*(x-L)≤4*r*b := by
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos l l)
    grind
  have :=sqr (x-L)
  exact ⟨d,Int.le_of_mul_le_mul_left (by omega : (4*r)*(x-L)≤(4*r)*b) (by omega)⟩

theorem dichotomy (f : limit n a c) (u : safe r a c x L b)
    (s : Step r L x y z R p q w) (g : p+q+w≤26) :
    n*(27-p-q-w)≤2*q-p-w ∨ x-L≤b := by
  by_cases i : n*(27-p-q-w)≤2*q-p-w
  · exact Or.inl i
  have h:=narrow s g f (by omega)
  have :=Int.mul_nonneg (by omega : 0≤27-p-q-w-1) (by have :=f.2.1;omega : 0≤c)
  have k : c*(x+L+3)≤a*(r-1) := by grind
  exact Or.inr (safeDebt u f.2.1 s.hr s.hx s.hL (Bank.size s g).2.2.1 k).2
end E612.Shoal
