import DuneCap
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

structure Arc2 (r : Int) (ξ η α β τ : Rat) (p q w : Int) : Prop where
  kind : Kind p q w
  time : 0≤τ
  down : ξ-α=((q:Rat)-w)*τ
  up : β-η=((q:Rat)-p)*τ
  start : cell r p q w ξ η
  finish : cell r p q w α β

theorem segment (s : Paid r ξ η α β τ p q w) : Arc2 r ξ η α β τ p q w := by
  have :=details s
  exact ⟨s.kind,s.time,s.down,s.up,contained s (by grind) (by grind) (by grind) (by grind),
    contained s (by grind) (by grind) (by grind) (by grind)⟩

abbrev Gauge := Rat → Rat → Rat
def respects (r : Int) (P : Gauge) := ∀ ξ η α β,
    W r ξ η≤W r α β → α-β≤ξ-η → P ξ η≤P α β

def localRule (r : Int) (l o : Rat) (P : Gauge) :=
  ∀ ξ η α β τ p q w, Arc2 r ξ η α β τ p q w →
    l≤W r ξ η → ξ-η≤o → weight p q w*τ≤P α β-P ξ η

theorem sumOf {P : Gauge}
    (m : respects r P) (u : localRule r l o P)
    (s : Walk r ξ η α β i) (a : l≤W r ξ η) (b : ξ-η≤o) :
    i≤P α β-P ξ η := by
  induction s with
  | @drift x y u v i j t f =>
    have :=m x y u v f (by grind);grind
  | move d => exact u _ _ _ _ _ _ _ _ (segment d) a b
  | join g h ih jh =>
    have :=span g
    have :=ih a b
    have :=jh (by grind) (by grind)
    grind

def increase (P : Rat → Rat) := ∀ a b, a≤b → P a≤P b
def advanceBy (r : Int) (l o κ μ δ : Rat) :=
  ∃ P : Rat → Rat, increase P ∧ P μ-P l<κ ∧
  ∀ ξ η α β τ p q w, Arc2 r ξ η α β τ p q w →
    l≤W r ξ η → ξ-η≤o → δ≤α-β →
    weight p q w*τ≤P (W r α β)-P (W r ξ η)
def retreatBy (r : Int) (l o κ μ δ : Rat) :=
  ∃ P : Rat → Rat, increase P ∧ P μ-P δ<κ ∧
  ∀ ξ η α β τ p q w, Arc2 r ξ η α β τ p q w →
    l≤W r ξ η → ξ-η≤o → δ≤α-β →
    weight p q w*τ≤P (ξ-η)-P (α-β)

theorem forward (m : advanceBy r l o κ μ δ) (s : Walk r ξ η α β κ)
    (a : l≤W r ξ η) (b : ξ-η≤o) (d : δ≤α-β) : μ<W r α β := by
  obtain ⟨P,i,v,u⟩:=m
  have h : κ≤P (W r α β)-P (W r ξ η) := by
    clear v
    induction s with
    | @drift x y u v g j t f =>
      have :=i _ _ f;grind
    | move t => exact u _ _ _ _ _ _ _ _ (segment t) a b d
    | join g h ih jh =>
      have :=span g;have :=span h
      have :=ih a b (by grind)
      have :=jh (by grind) (by grind) d
      grind
  have :=i _ _ a
  by_cases c : W r α β≤μ
  · have :=i _ _ c;grind
  grind

theorem backward (m : retreatBy r l o κ μ δ) (s : Walk r ξ η α β κ)
    (a : l≤W r ξ η) (b : ξ-η≤o) (d : δ≤α-β) : μ<ξ-η := by
  obtain ⟨P,i,v,u⟩:=m
  have h : κ≤P (ξ-η)-P (α-β) := by
    clear v
    induction s with
    | @drift x y u v g j t f =>
      have :=i (u-v) (x-y) (by grind);grind
    | move t => exact u _ _ _ _ _ _ _ _ (segment t) a b d
    | join g h ih jh =>
      have :=span g;have :=span h
      have :=ih a b (by grind)
      have :=jh (by grind) (by grind) d
      grind
  have :=i _ _ d
  by_cases c : ξ-η≤μ
  · have :=i _ _ c;grind
  grind
end E612.Dune
