import DuneCap
import StairPay
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def lineOf (b c : Int) := (b=4896 ∧ c=0) ∨
    (b=3744 ∧ c=576) ∨
    (b=2880 ∧ c=1152) ∨
    (b=2448 ∧ c=1476) ∨
    (b=2304 ∧ c=1620) ∨
    (b=1584 ∧ c=2700) ∨
    (b=1152 ∧ c=3708) ∨
    (b=864 ∧ c=4860)
def Touch (P : CurveR) (r : Int) (β : Rat) :=
  ∃ b c, lineOf b c ∧ P r β=beam b c r β ∧ ∀ η, P r η≤beam b c r η

theorem onBeam (a : lineOf b c) : Touch (beam b c) r β :=
  ⟨_,_,a,rfl,fun _=>by grind⟩
theorem onLow {G H : CurveR} (a : Touch G r β) (b : Touch H r β) :
    Touch (Dune.lower G H) r β := by
  by_cases e : G r β≤H r β
  · obtain ⟨s,t,f,l,h⟩:=a
    exact ⟨s,t,f,by unfold Dune.lower;rw [Rat.min_def];grind,fun η=>by
      have :=h η;unfold Dune.lower;rw [Rat.min_def];grind⟩
  obtain ⟨s,t,f,l,h⟩:=b
  exact ⟨s,t,f,by unfold Dune.lower;rw [Rat.min_def];grind,fun η=>by
    have :=h η;unfold Dune.lower;rw [Rat.min_def];grind⟩
theorem active (r : Int) (β : Rat) : Touch h7 r β := by
  have v0 : Touch h0 r β := onBeam (by unfold lineOf;decide)
  have v1 : Touch h1 r β := onLow v0 (onBeam (by unfold lineOf;decide))
  have v2 : Touch h2 r β := onLow v1 (onBeam (by unfold lineOf;decide))
  have v3 : Touch h3 r β := onLow v2 (onBeam (by unfold lineOf;decide))
  have v4 : Touch h4 r β := onLow v3 (onBeam (by unfold lineOf;decide))
  have v5 : Touch h5 r β := onLow v4 (onBeam (by unfold lineOf;decide))
  have v6 : Touch h6 r β := onLow v5 (onBeam (by unfold lineOf;decide))
  have v7 : Touch h7 r β := onLow v6 (onBeam (by unfold lineOf;decide))
  exact v7

def Face (r : Int) (P : Request) (θ l o κ : Rat) :=
  ∀ {p q w b c : Int} {α β : Rat}, Kind p q w → cell r p q w α β →
    l≤α-β → α-β≤o → κ≤Dune.W r α β → lineOf b c →
    h7 r β=beam b c r β →
    ∃ i, 0≤i ∧ weight p q w-θ*((b:Rat)*(q-(p:Rat))-576*(q-(w:Rat)))≤
      i*((q-(w:Rat))+(q-(p:Rat))) ∧ (i=0 ∨ P i (Dune.W r α β))
end E612.Stair
