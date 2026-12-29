import DuneCut
import PortActual
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem lateStop (u : contradictionAt r l o κ) (i : 0≤κ) (j : κ≤θ)
    (a : l≤W r A B+2016*(θ-κ)) (b : (A:Rat)-B≤o) : absent r A B θ := by
  intro ξ η s
  obtain ⟨x,y,h1,h2⟩:=halves s i j
  have t:=span h1
  obtain ⟨f,g,m,v⟩:=u
  have c:=predict m (show l≤W r x y by grind) (show x-y≤o by grind)
    (hold r t.2.2.1) (castWalk h2 (by grind))
  grind

theorem extended (u : contradictionAt r l o κ) (i : 0≤κ) (j : 2*κ≤b)
    (a : l+2016*κ≤W r A B+1008*b) (b0 : (A:Rat)-B≤o) (g0 : 2*A≤15*r) :
    funded r A B b := by
  let θ:=(b:Rat)/2
  have h : θ*2=b := Rat.div_mul_cancel (by decide)
  exact sufficient g0 (κ:=θ) (by grind) (by grind) (lateStop u i (by grind) (by grind) b0)

def test (r A B b : Int) :=
  4*r≤5*b ∧ 38232*r≤5*(576*A+g7 r B)+5040*b
def property (r : Int) :=
  contradictionAt r (6840*(r:Rat)) (15*(r:Rat)/2) (2*(r:Rat)/5)

theorem covered (u : property r) (s : test r A B b)
    (hr : 16≤r) (g0 : 2*A≤15*r) (d : 1≤B) : funded r A B b := by
  have :=Rat.intCast_le_intCast.mpr hr
  have :=Rat.intCast_le_intCast.mpr g0
  have :=Rat.intCast_le_intCast.mpr d
  have :=Rat.intCast_le_intCast.mpr s.1
  have :=Rat.intCast_le_intCast.mpr s.2
  have :=Rat.div_mul_cancel (a:=15*(r:Rat)) (b:=2) (by decide)
  have :=Rat.div_mul_cancel (a:=2*(r:Rat)) (b:=5) (by decide)
  unfold property at u
  apply extended u _ _ _ _ g0
  · grind
  · grind
  · rw [exactW];grind
  grind

theorem sample (k : Int) (g : 2≤k) :
    test (1000*k) (7005*k) (610*k) (2*(404*k-1)-Reef.tag (1000*k) (13088*k-12) (824*k-1)) := by
  have :=Reef.tagBound (r:=1000*k) (A:=13088*k-12) (B:=824*k-1)
    (by omega) (by unfold Bridge.sector;omega)
  unfold test g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 Lagoon.line
  omega

theorem corner (k : Int) (g : 2≤k) (u : property (1000*k)) :
    funded (1000*k) (7005*k) (610*k)
      (2*(404*k-1)-Reef.tag (1000*k) (13088*k-12) (824*k-1)) :=
  covered u (sample k g) (by omega) (by omega) (by omega)
end E612.Dune
