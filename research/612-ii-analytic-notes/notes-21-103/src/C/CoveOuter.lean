import CoveFactor
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem outside (s : Step r L x y z R p q w) (a : L≤x) (i : live r x L h)
    (b : 0≤h) (j : 13*r<2*(x+h)) : 5*r<x ∧ 48*r≤5*(x+4*L) := by
  have :=s.hr;have :=facts b i;omega

theorem upperSpeed (s : Step r L x y z R p q w) (a : L≤x) (i : live r x L h)
    (b : 0≤h) (j : 13*r<2*(x+h)) (g : p+q+w≤26) :
    19*(27-p-q-w)≤2*q-p-w ∧
      (11*(27-p-q-w)≤4*(q-p)-(q-w) ∨ (p=10 ∧ q=15 ∧ w=1)) := by
  have o:=outside s a i b j;have :=facts b i
  have :=lowTotal s (by omega);have :=s.hp;have :=s.hw
  by_cases t : 2≤w ∨ 16≤q
  · by_cases d : 2*q-p-w<19*(27-p-q-w)
    · have :=coreSlow s g a ⟨by omega,by omega⟩ t d;omega
    omega
  obtain ⟨_,_,_,_,u⟩:=upperClip s g
  have :=s.left;have :=s.hr
  rcases (show q=14 ∨ q=15 by omega) with rfl|rfl
  · have :=u 1 4 15 2 (by decide) (by decide) (by omega) (by omega);omega
  by_cases f : p≤9
  · have :=u 1 4 13 5 (by decide) (by decide) (by omega) (by omega);omega
  omega

theorem nonplus (s : Step r L x y z R p q w) (a : L≤x) (i : live r x L h)
    (b : 0≤h) (j : 13*r<2*(x+h)) (g : p+q+w≤27) :
    score r x L≤score r R z+154*(p+q+w-27) := by
  have :=lowTotal s g;have :=s.left;have :=s.right
  have :=s.hp;have :=s.hw;have :=s.hr
  have d : 11*(27-p-q-w)≤4*(q-p)-(q-w) ∨
       (p=10 ∧ q=15 ∧ w=1) ∨ (p=12 ∧ q=14 ∧ w=1) := by
    by_cases v : p+q+w≤26
    · have :=upperSpeed s a i b j v;omega
    omega
  have :=s.last;have :=s.triple;have :=facts b i
  rcases d with d|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals unfold score firstCap nextCap;omega

theorem transit (s : Step r L x y z R p q w) (a : L≤x) (i : live r x L h)
    (b : 0≤h) (j : 13*r<2*(x+h)) (g : p+q+w-27≤h) :
    live r R z (h-(p+q+w-27)) ∧ score r x L≤score r R z+154*(p+q+w-27) := by
  have f : score r x L≤score r R z+154*(p+q+w-27) := by
    by_cases t : p+q+w≤27
    · exact nonplus s a i b j t
    exact moveCost s a i (by omega) g
  have :=horizontal s a;have :=s.right
  unfold live at *;omega
end E612.Cove
