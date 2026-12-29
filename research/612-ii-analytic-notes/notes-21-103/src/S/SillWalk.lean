import SillSlice
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem journey (d : 16≤r) (g : 2*ξ≤15*r) (s : Walk r ξ η α β τ) (t : SafeAt r ξ η ι) :
    SafeAt r α β (ι-τ) := by
  induction s generalizing ι with
  | @drift x y a b i j k l =>
    have f:=driftV d g t.1 i j l
    have :=upward d (show a-b≤x-y by grind)
    obtain ⟨_,_,_⟩:=t;exact ⟨by grind,by grind,by grind⟩
  | move u => exact transport d u t
  | @join x y a b c e i j u v ih jh =>
    have :=span u
    have f:=jh (by grind) (ih g t)
    rwa [show ι-(i+j)=ι-i-j by grind]

theorem paidWalk (d : 16≤r) (g : 2*ξ≤15*r) (s : Walk r ξ η α β τ) (t : SafeAt r ξ η ι) :
    τ≤ι := by
  have :=nonneg d (journey d g s t) (span s).2.2.1
  grind

theorem upper (d : 16≤r) (g : 2*ξ≤15*r) (s : Walk r ξ η α β τ)
    (t : 8064*(r:Rat)≤W r ξ η) : 1045*τ≤313*r := by
  have :=Rat.div_mul_cancel (a:=313*(r:Rat)) (b:=1045) (by decide)
  have :=paidWalk d g s (guard d g t (ι:=313*(r:Rat)/1045) (by grind))
  grind

theorem extended (d : 16≤r) (g : 2*ξ≤15*r) (s : Walk r ξ η α β τ)
    (i : 313*(r:Rat)≤1045*ι)
    (t : (1045*8064+2016*313)*(r:Rat)≤1045*(W r ξ η+2016*ι)) : τ≤ι := by
  by_cases a : τ≤ι
  · exact a
  let k:=313*(r:Rat)/1045
  have :=Rat.intCast_le_intCast.mpr d
  have b : k*1045=313*(r:Rat) := Rat.div_mul_cancel (by decide)
  obtain ⟨μ,ν,v,u⟩:=atTime s (δ:=ι-k) (by grind) (by grind)
  have :=span v
  have f:=upper d (by grind) u (by grind)
  grind
end E612.Sill
