import RungFinal
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def level (r x z : Int) := 149*r≤16*x+44*z ∧ 179*r≤16*x+64*z ∧ 5*r<x+z

theorem ceilingW (r : Int) (ξ η : Rat) :
    W r ξ η≤576*ξ+1152*η+3708*r ∧ W r ξ η≤576*ξ+1584*η+2700*r ∧
    W r ξ η≤576*ξ+2304*η+1620*r := by
  unfold W h7 h6 h5 h4 Dune.lower beam
  simp only [Rat.min_def];grind

theorem threshold (t : 8064*(r:Rat)≤W r ξ η) (h : η≤ξ) (d : 16≤r)
    (a : ξ≤x) (b : η≤z) : level r x z := by
  have :=ceilingW r ξ η
  have :=Rat.intCast_le_intCast.mpr d
  exact ⟨Rat.intCast_le_intCast.mp (by grind),Rat.intCast_le_intCast.mp (by grind),
    Rat.intCast_lt_intCast.mp (by grind)⟩

theorem cases (s : Step r L x y z R p q w) (v : p+q+w≤26) (g : level r x z) :
    10*(27-p-q-w)≤2*q-p-w ∧
    (2*q-p-w<19*(27-p-q-w) →
      (q=14 ∧ p+w=12) ∨ (15≤q ∧ q≤19 ∧ p+w=25-q)) := by
  have f:=g.2.2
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

theorem price (s : Step r L x y z R p q w) (v : p+q+w≤26) (g : level r x z) :
    11*(27-p-q-w)≤4*(q-p)-(q-w) ∧
    (3*r<2*z → 33*(27-p-q-w)≤11*(q-p)-3*(q-w)) := by
  have h:=(cases s v g).2
  have :=s.hr;have :=s.hp;have :=s.hw;have :=lowTotal s (by omega)
  obtain ⟨_,_,_,_,u⟩:=upperClip s v
  obtain ⟨g1,g2,g3⟩:=g
  by_cases e : 19*(27-p-q-w)≤2*q-p-w
  · by_cases e0 : q=15 ∧ 9≤p
    · obtain ⟨rfl,j⟩:=e0
      by_cases i : 10≤p
      · have :=u 1 4 14 4 (by omega) (by omega) (by omega) (by omega);omega
      have :=u 0 1 2 4 (by omega) (by omega) (by omega) (by omega);omega
    by_cases e0 : q=16 ∧ 9≤p
    · obtain ⟨rfl,j⟩:=e0
      have :=u 1 4 13 6 (by omega) (by omega) (by omega) (by omega);omega
    omega
  have l:=h (by omega)
  by_cases q0 : q=14
  · subst q
    by_cases i : 9≤p
    · have :=u 1 4 21 2 (by omega) (by omega) (by omega) (by omega);omega
    omega
  by_cases q0 : q=15
  · subst q
    by_cases i : 7≤p
    · have :=u 4 11 61 5 (by omega) (by omega) (by omega) (by omega);omega
    omega
  by_cases q0 : q=16
  · subst q
    by_cases i : 7≤p
    · have :=u 4 11 50 7 (by omega) (by omega) (by omega) (by omega);omega
    omega
  by_cases q0 : q=17 ∧ 7≤p
  · obtain ⟨rfl,j⟩:=q0
    have :=u 1 4 11 9 (by omega) (by omega) (by omega) (by omega);omega
  omega
end E612.Sill
