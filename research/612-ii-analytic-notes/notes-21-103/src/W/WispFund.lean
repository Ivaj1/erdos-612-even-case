import WispScale
namespace E612.Wisp
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def ticket : Prop := ∃ F : Gauge, ∃ P Q : Bound, PairRule atSite edge F P Q (24/65)

theorem upper (t : ticket) (d : 200≤r) (g : ground r ξ η) (s : Walk r ξ η α β τ) :
    65*τ≤24*r := by
  obtain ⟨_,_,_,a⟩:=t
  have h:=transport a (path d s g)
  have :=Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (positive d))
  have :=clear d τ;grind

theorem extended (d : 200≤r) (g : 2*ξ≤15*r) (i : 0≤η) (s : Walk r ξ η α β τ)
    (t : ticket) (a : 24*(r:Rat)≤65*ι)
    (j : (576*864)*(r:Rat)≤65*(W r ξ η+2016*ι)) : τ≤ι := by
  by_cases e : τ≤ι
  · exact e
  let k:=24*(r:Rat)/65
  have :=positive d
  have c : k*65=24*(r:Rat) := Rat.div_mul_cancel (by decide)
  obtain ⟨μ,ν,v,u⟩:=atTime s (δ:=ι-k) (by grind) (by grind)
  have :=span v
  have f:=upper t d (by unfold ground;grind) u
  grind

def ready (r A B b : Int) := 48*r≤65*b ∧ 576*864*r≤65*(Crest.H r A B+1008*b)
theorem paid (t : ticket) (d : 200≤r) (g : 2*A≤15*r) (i : 1≤B)
    (a : ready r A B b) : funded r A B b := by
  have :=Rat.intCast_le_intCast.mpr g
  have :=Rat.intCast_le_intCast.mpr i
  have :=Rat.intCast_le_intCast.mpr a.1
  unfold ready Crest.H at a
  have :=Rat.intCast_le_intCast.mpr a.2
  have :=Rat.div_mul_cancel (a:=(b:Rat)) (b:=2) (by decide)
  apply Sill.enough g
  intro ξ η τ s
  have f:=extended d (by grind) (by grind) s t (ι:=(b:Rat)/2) (by grind) (by rw [exactW];grind)
  grind

theorem family (t : ticket) (k : Int) (g : 100≤k) :
    funded (2000*k) (14067*k) (1222*k)
      (2*(740*k-1)-Reef.tag (2000*k) (26321*k-12) (1358*k-1)) := by
  have a:=Strait.amount k g
  dsimp only at a
  apply paid t (by omega) (by omega) (by omega)
  unfold ready;omega

theorem second (t : ticket) (k : Int) (g : 2≤k) :
    funded (1000*k) (7005*k) (610*k)
      (2*(404*k-1)-Reef.tag (1000*k) (13088*k-12) (824*k-1)) := by
  have :=Reef.tagBound (r:=1000*k) (A:=13088*k-12) (B:=824*k-1)
    (by omega) (by unfold Bridge.sector;omega)
  apply paid t (by omega) (by omega) (by omega)
  unfold ready Crest.H g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 Lagoon.line
  omega
end E612.Wisp
