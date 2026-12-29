import StairFront
import StraitTests
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def chart (r : Int) := DoubleBound r (6912*(r:Rat)) (15*(r:Rat)/2) (1479*(r:Rat)/4000) ((r:Rat)/20)

def zone (r A B b : Int) := 1279*r≤2000*b ∧
  957177*r≤125*(576*A+g7 r B+1008*b) ∧ 385776*r≤25*(576*A+g7 r B+11520*b)

theorem covered (p : chart r) (s : zone r A B b) (hr : 16≤r)
    (g : 2*A≤15*r) (d : 1≤B) : funded r A B b := by
  have :=Rat.intCast_le_intCast.mpr hr
  have :=Rat.intCast_le_intCast.mpr g
  have :=Rat.intCast_le_intCast.mpr d
  have :=Rat.intCast_le_intCast.mpr s.1
  have :=Rat.intCast_le_intCast.mpr s.2.1
  have :=Rat.intCast_le_intCast.mpr s.2.2
  have :=Rat.div_mul_cancel (a:=15*(r:Rat)) (b:=2) (by decide)
  have :=Rat.div_mul_cancel (a:=1479*(r:Rat)) (b:=4000) (by decide)
  have :=Rat.div_mul_cancel (a:=(r:Rat)) (b:=20) (by decide)
  have :=Rat.div_mul_cancel (a:=(b:Rat)) (b:=2) (by decide)
  apply sufficient (κ:=(b:Rat)/2) g (by grind) (by grind)
  apply fromTwo p
  · grind
  · grind
  · grind
  · rw [exactW];grind
  · rw [exactW];grind
  grind

theorem sample (k : Int) (g : 100≤k) :
    zone (2000*k) (14067*k) (1222*k) (2*(740*k-1)-Reef.tag (2000*k) (26321*k-12) (1358*k-1)) := by
  have a:=Strait.amount k g
  dsimp only at a
  unfold zone
  unfold Crest.H at a
  omega

theorem family (k : Int) (g : 100≤k) (u : chart (2000*k)) :
    funded (2000*k) (14067*k) (1222*k)
      (2*(740*k-1)-Reef.tag (2000*k) (26321*k-12) (1358*k-1)) :=
  covered u (sample k g) (by omega) (by omega) (by omega)

theorem second (k : Int) (g : 2≤k) (u : chart (1000*k)) :
    funded (1000*k) (7005*k) (610*k)
      (2*(404*k-1)-Reef.tag (1000*k) (13088*k-12) (824*k-1)) := by
  have :=Reef.tagBound (r:=1000*k) (A:=13088*k-12) (B:=824*k-1)
    (by omega) (by unfold Bridge.sector;omega)
  apply covered u _ (by omega) (by omega) (by omega)
  unfold zone g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 Lagoon.line
  omega
end E612.Stair
