import SeaExplicit
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def hurdles (u v i j l o κ : Rat) :=
  0≤κ ∧ κ≤o ∧ 14*κ≤u ∧ 15*κ≤u+i ∧ 16*κ≤u+i+j ∧ 17*κ≤u+i+j+l ∧
  36*κ≤v ∧ 55*κ≤v+19*i ∧ 74*κ≤v+19*(i+j) ∧ 93*κ≤v+19*(i+j+l)

theorem linear (ord : i≤j ∧ j≤l) :
    limits ξ η α β κ i j l o ↔ hurdles (ξ-α) (10*(β-η)-(ξ-α)) i j l o κ := by
  unfold limits used hurdles
  simp only [Rat.min_def];grind

theorem affine (h : range ρ ξ η) (u : 6*ρ≤α) (v : β≤ρ) :
    Flow ρ ξ η α β κ ↔ hurdles (ξ-α) (10*(β-η)-(ξ-α))
      (c1 ρ ξ η) (c2 ρ ξ η) (c3 ρ ξ η) (c4 ρ ξ η) κ :=
  (explicitFormula h u v).trans (linear (by have :=(explicitPlan h).ord;grind))

def gateA (s : Rat) := (1833663*s-23024434)/27417600
def gateB (s : Rat) := (566463*s-491314)/9400320
def gate (s : Rat) := min (gateA s) (gateB s)

theorem scaledRange (h : 80≤σ) : range (σ+2) (7*σ-2) (σ/2+1) := by
  have :=Rat.div_mul_cancel (a:=σ) (b:=2) (by decide)
  unfold range;grind

theorem inputs (h : 80≤σ) :
    84*c1 (σ+2) (7*σ-2) (σ/2+1) = 3*σ-10 ∧
    10080*c2 (σ+2) (7*σ-2) (σ/2+1) = 471*σ-898 ∧
    537600*c3 (σ+2) (7*σ-2) (σ/2+1) = 29301*σ-36518 ∧
    9400320*c4 (σ+2) (7*σ-2) (σ/2+1) = 566463*σ-491314 := by
  have t:=explicitPlan (scaledRange h)
  have :=t.t1;have :=t.t2;have :=t.t3;have :=t.t4
  have :=Rat.div_mul_cancel (a:=σ) (b:=2) (by decide)
  unfold level15 level16 level17 level18 at *
  grind

theorem factors (σ : Rat) : 27417600*gateA σ=1833663*σ-23024434 ∧
    9400320*gateB σ=566463*σ-491314 := by
  have :=Rat.div_mul_cancel (a:=1833663*σ-23024434) (b:=27417600) (by decide)
  have :=Rat.div_mul_cancel (a:=566463*σ-491314) (b:=9400320) (by decide)
  unfold gateA gateB;grind

theorem switch (σ : Rat) : gateB σ≤gateA σ ↔ 259097218≤2177751*σ := by
  have :=factors σ;grind

theorem exactGate (h : 80≤σ) :
    Flow (σ+2) (7*σ-2) (σ/2+1) (6*(σ+2)) (σ+2) κ ↔ 0≤κ ∧ κ≤gate σ := by
  have :=inputs h;have :=factors σ
  have :=Rat.div_mul_cancel (a:=σ) (b:=2) (by decide)
  rw [affine (scaledRange h) (by grind) (by grind)]
  unfold hurdles gate;rw [Rat.min_def];grind
end E612.Sea
