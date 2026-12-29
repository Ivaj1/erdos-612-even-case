import SeaShift
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

structure Arc (ρ ξ η α β τ : Rat) (p q w : Int) : Prop where
  shape : Kind p q w
  time : 0≤τ
  start : left ρ ξ η p q
  finish : left ρ β α w q
  down : ξ-α=((q:Rat)-w)*τ
  up : β-η=((q:Rat)-p)*τ
  side : β≤α

inductive Flow (ρ : Rat) : Rat → Rat → Rat → Rat → Rat → Prop where
 | free {ξ η α β : Rat} (h : α≤ξ) (v : ξ-α≤10*(β-η)) (d : β≤α) :
     Flow ρ ξ η α β 0
 | take {ξ η α β τ : Rat} {p q w : Int} (a : Arc ρ ξ η α β τ p q w) :
     Flow ρ ξ η α β ((27-(p:Rat)-q-w)*τ)
 | join {ξ η α β μ ν i j : Rat} (a : Flow ρ ξ η α β i) (b : Flow ρ α β μ ν j) :
     Flow ρ ξ η μ ν (i+j)

theorem flowCast (s : Flow ρ ξ η α β i) (h : i=j) : Flow ρ ξ η α β j := by rwa [← h]

theorem factRat (a : Kind p q w) :
    0<(q:Rat)-w ∧ 0<(q:Rat)-p ∧ 0<27-(p:Rat)-q-w ∧
    2*(27-(p:Rat)-q-w)≤((q:Rat)-w)+((q:Rat)-p) := by
  obtain ⟨b,c,d,e⟩:=a.facts
  have :=Rat.intCast_lt_intCast.mpr b
  have :=Rat.intCast_lt_intCast.mpr c
  have :=Rat.intCast_lt_intCast.mpr d
  have :=Rat.intCast_le_intCast.mpr e
  grind

theorem motion (g : Arc ρ ξ η α β τ p q w) :
    α≤ξ ∧ η≤β ∧ β≤α ∧ 0≤(27-(p:Rat)-q-w)*τ ∧
    2*((27-(p:Rat)-q-w)*τ)≤ξ-η-(α-β) := by
  obtain ⟨a,b,c,d⟩:=factRat g.shape
  have :=Rat.mul_nonneg (Rat.le_of_lt a) g.time
  have :=Rat.mul_nonneg (Rat.le_of_lt b) g.time
  have :=Rat.mul_nonneg (Rat.le_of_lt c) g.time
  have :=Rat.mul_le_mul_of_nonneg_right d g.time
  have :=g.down;have :=g.up;have :=g.side
  grind

theorem envelope (t : Flow ρ ξ η α β κ) :
    α≤ξ ∧ η≤β ∧ β≤α ∧ 0≤κ ∧ 2*κ≤ξ-η-(α-β) := by
  induction t with
  | free => grind
  | take a => exact motion a
  | join => grind

theorem smaller (g : Kind p q w) (a : left ρ ξ η p q)
    (b : α≤ξ) (c : η≤β) : left ρ α β p q := by
  have :=Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt (factRat g).2.1)
  have :=Rat.mul_le_mul_of_nonneg_left c
    (show 0≤(p:Rat) by have :=Rat.intCast_le_intCast.mpr g.hp;grind)
  unfold left at *
  grind

theorem reverseKind (g : Kind p q w) : Kind w q p :=
  ⟨g.hw,g.hp,g.hq,by have :=g.loss;omega⟩
end E612.Sea
