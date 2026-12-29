import SoundSector
namespace E612.Sound
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def checkpoint2 := ∃ P : Profile, Iteration P ∧ 79≤5*P.T 0

theorem upper (c : checkpoint2) (m : 16≤r) (x0 : 2*A≤15*r)
    (j : 0≤θ) (k0 : θ≤1) (r0 : 80*θ≤(r:Rat))
    (l : 12*(r:Rat)+41*θ≤W A B) (a0 : (r:Rat)-9*θ≤(b:Rat)) : funded r A B b := by
  intro C D n N o y z R p q w a u b0
  by_cases f : ((b-2*n:Int):Rat)<Sea.bill (C-D) (z-R) (p+q+w-27)
  case neg => grind
  exfalso
  obtain ⟨ξ,κ,s,j0⟩:=reach a u b0 f
  obtain ⟨P,t,z0⟩:=c
  have hr:=Rat.intCast_le_intCast.mpr m
  have x:=Rat.intCast_le_intCast.mpr x0
  have g : Base r (W A B) κ θ:=⟨by grind,j,k0,r0,l,by grind⟩
  have :=startBound s g t
  have :=Rat.mul_le_mul_of_nonneg_left z0 (Rat.le_of_lt (grow g))
  unfold diff W at *
  grind

theorem near (c : checkpoint2) (m : 16≤r) (x0 : 2*A≤15*r)
    (b0 : r-9≤b) (h : 71*r≤80*b)
    (w0 : 12*r≤A+10*B) (j : 41*(r-b)≤9*(A+10*B-12*r)) : funded r A B b := by
  have :=Rat.intCast_le_intCast.mpr m
  have :=Rat.intCast_le_intCast.mpr w0
  by_cases u : b<r
  · have :=Rat.intCast_lt_intCast.mpr u
    have :=Rat.intCast_le_intCast.mpr b0
    have :=Rat.intCast_le_intCast.mpr h
    have :=Rat.intCast_le_intCast.mpr j
    have :=Rat.div_mul_cancel (a:=(r:Rat)-b) (b:=9) (by decide)
    exact upper (θ:=((r:Rat)-b)/9) c m x0 (by grind) (by grind) (by grind) (by unfold W;grind) (by grind)
  have :=Rat.intCast_le_intCast.mpr (by omega : r≤b)
  exact upper (θ:=0) c m x0 (by grind) (by grind) (by grind) (by unfold W;grind) (by grind)

theorem partOne (c : checkpoint2) : checkpoint := by
  obtain ⟨P,t,z⟩:=c
  exact ⟨P,t,by grind⟩
end E612.Sound
