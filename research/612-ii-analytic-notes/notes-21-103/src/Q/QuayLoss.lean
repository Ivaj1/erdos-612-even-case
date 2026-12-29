import QuayCap
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem fast (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L)
    (g : p+q+w≤26) (f : 19*(27-p-q-w)≤2*q-p-w) :
    coin r x L+max 697 (rate r x)*(27-p-q-w)≤coin r R z := by
  have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  have :=s.left;have :=s.right;have :=(limits s a i g).2.2
  have :=(large s a i g).2.2
  by_cases t : p=10 ∧ q=15 ∧ w=1
  · obtain ⟨rfl,rfl,rfl⟩:=t
    have :=s.last;have :=s.triple
    unfold coin cut rate
    (repeat' split) <;> omega
  by_cases t1 : p=9 ∧ q=15 ∧ w=2
  · obtain ⟨rfl,rfl,rfl⟩:=t1
    unfold coin cut rate
    (repeat' split) <;> omega
  have h : 703*(27-p-q-w)≤41*(5*(q-p)-(q-w)) := by omega
  have : max 697 (rate r x)≤703 := by unfold rate;(repeat' split) <;> omega
  have :=Int.mul_le_mul_of_nonneg_right this (by omega : 0≤27-p-q-w)
  unfold coin cut;omega

open scoped Classical
theorem slow (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L)
    (g : p+q+w≤26) (f : 2*q-p-w<19*(27-p-q-w)) :
    coin r x L+(if short p q w then 328 else 451)*(27-p-q-w)≤coin r R z ∧
    rate r x≤(if short p q w then 328 else 451) := by
  have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  have :=s.left;have :=s.right;have :=(limits s a i g).2.1
  have :=large s a i g
  by_cases t : short p q w
  · simp only [ite_eq_left t]
    have :=this.1 t
    obtain ⟨rfl,rfl,rfl⟩:=t
    unfold coin cut rate;(repeat' split) <;> omega
  have :=(limits s a i g).2.1.resolve_right t
  have j : 2*x≤13*r := by have :=(large s a i g).2.1;omega
  simp only [ite_eq_right t]
  unfold coin cut rate;(repeat' split) <;> omega

theorem neutral (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L)
    (g : p+q+w=27) : coin r x L≤coin r R z := by
  have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  have :=s.left;have :=s.right;have :=s.hr
  by_cases d : 0≤5*(q-p)-(q-w)
  · unfold coin cut;omega
  have : p=12 ∧ q=14 ∧ w=1 := by omega
  obtain ⟨rfl,rfl,rfl⟩:=this
  have :=s.last;have :=s.triple;have :=i.2.1
  unfold coin cut;omega
end E612.Quay
