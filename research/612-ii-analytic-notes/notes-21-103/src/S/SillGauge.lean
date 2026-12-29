import SillPrice
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def V12 (r : Int) (ξ η : Rat) :=
  min (12*ξ+51*η-3*r) (min (12*ξ+48*η) (12*ξ+44*η+6*r))
def addend (r : Int) (η : Rat) :=
  max (-1620*(r:Rat)) (max (528*η-2412*r) (max (960*η-3420*r) (1248*η-4572*r)))

theorem formula (d : 16≤r) (g : 2*ξ≤15*r) (t : 8064*(r:Rat)≤W r ξ η) :
    48*V12 r ξ η=W r ξ η+addend r η := by
  have :=Rat.intCast_le_intCast.mpr d
  have :=ceilingW r ξ η
  have e : h3 r η=2448*η+1476*r := by
    unfold h3 h2 h1 h0 Dune.lower beam
    simp only [Rat.min_def];grind
  unfold V12 addend W h7 h6 h5 h4 Dune.lower beam
  rw [e]
  simp only [Rat.min_def,Rat.max_def]
  grind

theorem floorV (d : 16≤r) (g : 2*ξ≤15*r) (t : 8064*(r:Rat)≤W r ξ η) :
    537*(r:Rat)≤4*V12 r ξ η := by
  have h:=formula d g t
  unfold addend at h
  simp only [Rat.max_def] at h;grind

theorem driftV (d : 16≤r) (g : 2*ξ≤15*r) (t : 8064*(r:Rat)≤W r ξ η)
    (x0 : α≤ξ) (y0 : η≤β) (u : W r ξ η≤W r α β) : V12 r ξ η≤V12 r α β := by
  have h:=formula d g t
  have i:=formula d (by grind : 2*α≤15*r) (by grind : 8064*(r:Rat)≤W r α β)
  unfold addend at h i
  simp only [Rat.max_def] at h i;grind

theorem payV (s : Paid r ξ η α β τ p q w) (t : 8064*(r:Rat)≤W r ξ η) :
    V12 r ξ η+132*(weight p q w*τ)≤V12 r α β := by
  have d:=details s
  obtain ⟨L,x,y,z,R,m,a,g0,x1,y1,x2,y2⟩:=s.range
  have h:=threshold t (by grind) m.hr x1 (by grind : η≤z)
  obtain ⟨j,l⟩:=price m s.kind.loss h
  have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr j) s.time
  have :=s.up;have :=s.down
  by_cases f : 3*r<2*z
  · have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (l f)) s.time
    unfold V12 weight
    simp only [Rat.min_def];grind
  have :=Rat.intCast_le_intCast.mpr (show 2*z≤3*r by omega)
  unfold V12 weight
  simp only [Rat.min_def];grind
end E612.Sill
