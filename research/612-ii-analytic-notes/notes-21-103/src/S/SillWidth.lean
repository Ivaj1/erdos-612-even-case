import SillPrice
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem width (s : Step r L x y z R p q w) 
    (j : level r x z) (v : p+q+w≤26) : x≤6*r ∨ 4*(x-L)≤21*r := by
  have :=s.hp;have :=s.hw;have :=s.left;have :=s.hr
  have :=j.2.1;have :=lowTotal s (by omega)
  obtain ⟨_,_,_,_,u⟩:=upperClip s v
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with
    rfl|rfl|rfl|rfl|rfl|lo
  · have :=u 1 0 11 2 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases c : 10≤p
    · have :=u 1 4 14 4 (by omega) (by omega) (by omega) (by omega);omega
    by_cases c' : p=9
    · subst p
      have :=u 0 1 2 4 (by omega) (by omega) (by omega) (by omega)
      have :=s.triple;have :=s.first;omega
    have :=u 1 0 8 4 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases c : 9≤p
    · have :=u 1 4 13 6 (by omega) (by omega) (by omega) (by omega);omega
    by_cases c' : p=8
    · subst p;have :=s.triple;have :=s.first;omega
    have :=u 1 0 7 6 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases c : 8≤p
    · have :=u 1 4 12 8 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 0 7 8 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases c : 7≤p
    · have :=u 1 4 11 10 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 0 6 10 (by omega) (by omega) (by omega) (by omega);omega
  have t:=u 1 0 6 (2*q-27) (by omega) (by omega) (by omega) (by omega)
  have f : x≤6*r := by
    apply Int.le_of_mul_le_mul_left _ (by omega : 0<2*q-27)
    grind
  omega


theorem spanBound (s : Paid r ξ η α β τ p q w) (t : 8064*(r:Rat)≤W r ξ η) :
    4*(ξ-η)≤21*r := by
  obtain ⟨L,x,y,z,R,m,a,g0,x1,y1,x2,y2⟩:=s.range
  have :=details s;have :=ceilingW r ξ η
  have h:=threshold t (by grind) m.hr x1 (by grind : η≤z)
  rcases width m h s.kind.loss with f|f
  · have :=Rat.intCast_le_intCast.mpr f;have :=Rat.intCast_le_intCast.mpr m.hr;grind
  have :=Rat.intCast_le_intCast.mpr f;grind
end E612.Sill
