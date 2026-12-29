import SeaOuter
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

def fits (x y c : Rat) := 0≤c ∧ c≤max 0 x ∧ c≤x-y

theorem merge (a : fits ξ η κ) (b : fits η β τ) : fits ξ β (κ+τ) := by
  unfold fits at *
  simp only [Rat.max_def] at *
  grind

theorem blank (a : η≤ξ) : fits ξ η 0 := by
  unfold fits;rw [Rat.max_def];grind

theorem exactBill (a : 0≤κ) (b : 0≤η) (e : ξ-η=κ) : fits ξ η κ := by
  unfold fits;rw [Rat.max_def];grind

def level15 (ρ ξ η : Rat) := ξ+3*ρ-14*η
def level16 (ρ ξ η : Rat) := ξ+5*ρ-15*η
def level17 (ρ ξ η : Rat) := ξ+7*ρ-16*η
def level18 (ρ ξ η : Rat) := ξ+9*ρ-17*η

structure Times (ρ ξ η α β κ i j l o : Rat) : Prop where
  pos : 0≤i ∧ 0≤j ∧ 0≤l ∧ 0≤o
  sum : κ=i+j+l+o
  horiz : 14*i+15*j+16*l+17*o≤ξ-α
  vert : 36*i+55*j+74*l+93*o≤10*(β-η)-(ξ-α)
  at15 : fits (level15 ρ ξ η) (level15 ρ α β) (84*i)
  at16 : fits (level16 ρ ξ η) (level16 ρ α β) (89*i+120*j)
  at17 : fits (level17 ρ ξ η) (level17 ρ α β) (94*i+127*j+160*l)
  at18 : fits (level18 ρ ξ η) (level18 ρ α β) (99*i+134*j+169*l+204*o)

theorem together {i' j' l' o' : Rat} (a : Times ρ ξ η α β κ i j l o)
    (b : Times ρ α β μ ν σ i' j' l' o') :
    Times ρ ξ η μ ν (κ+σ) (i+i') (j+j') (l+l') (o+o') := by
  have :=a.pos;have :=b.pos;have :=a.sum;have :=b.sum
  have :=a.horiz;have :=b.horiz;have :=a.vert;have :=b.vert
  refine ⟨by grind,by grind,by grind,by grind,?_,?_,?_,?_⟩
  · have :=merge a.at15 b.at15;unfold fits at *;grind
  · have :=merge a.at16 b.at16;unfold fits at *;grind
  · have :=merge a.at17 b.at17;unfold fits at *;grind
  · have :=merge a.at18 b.at18;unfold fits at *;grind

theorem noCost (a : α≤ξ) (b : ξ-α≤10*(β-η)) :
    Times ρ ξ η α β 0 0 0 0 0 := by
  refine ⟨by grind,by grind,by grind,by grind,?_,?_,?_,?_⟩
  all_goals
    simp only [Rat.mul_zero, Rat.add_zero]
    apply blank
    first | unfold level15;grind | unfold level16;grind | unfold level17;grind | unfold level18;grind
end E612.Sea
