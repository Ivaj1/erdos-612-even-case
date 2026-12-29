import DuneRise
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

structure Paid (r : Int) (ξ η α β τ : Rat) (p q w : Int) : Prop where
  kind : Kind p q w
  time : 0≤τ
  down : ξ-α=((q:Rat)-w)*τ
  up : β-η=((q:Rat)-p)*τ
  side : β≤α
  range : ∃ L x y z R, Step r L x y z R p q w ∧ L≤x ∧ 2*x≤15*r ∧
    ξ≤x ∧ (L:Rat)≤η ∧ (R:Rat)≤α ∧ β≤z

theorem sub (s : Step r L x y z R p q w) (a : L≤x) (g0 : 2*x≤15*r)
    (u : Kind p q w) (d : 0≤τ) (h : τ≤1) (f : ξ=(x:Rat)-((q:Rat)-w)*τ)
    (j : η=(L:Rat)+((q:Rat)-p)*τ) (v : η≤ξ) : Paid r x L ξ η τ p q w := by
  refine ⟨u,d,by grind,by grind,v,?xlo⟩
  case xlo =>
    have i:=factRat u
    have :=Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt i.1)
    have :=Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt i.2.1)
    have :=congrArg (fun n : Int => (n:Rat)) s.right
    have :=congrArg (fun n : Int => (n:Rat)) s.left
    exact ⟨_,_,_,_,_,s,a,g0,by grind,by grind,by grind,by grind⟩

theorem details (s : Paid r ξ η α β τ p q w) :
    α≤ξ ∧ η≤β ∧ β≤α ∧ 0≤weight p q w*τ ∧
    W r ξ η+2016*(weight p q w*τ)≤W r α β := by
  have ⟨i,j,k,l⟩:=factRat s.kind
  have :=Rat.mul_nonneg (Rat.le_of_lt i) s.time
  have :=Rat.mul_nonneg (Rat.le_of_lt j) s.time
  have :=Rat.mul_nonneg (Rat.le_of_lt k) s.time
  have :=s.down;have :=s.up
  obtain ⟨L,x,y,z,R,m,a,g0,_,_,_,e⟩:=s.range
  exact ⟨by grind, by grind,s.side,by unfold weight;grind,
    rising7 (tally m a g0 s.kind.loss) s.time e s.down s.up⟩

inductive Walk (r : Int) : Rat → Rat → Rat → Rat → Rat → Prop where
| drift {ξ η α β : Rat} (a : α≤ξ) (b : η≤β) (d : β≤α) (f : W r ξ η≤W r α β) : Walk r ξ η α β 0
| move {ξ η α β τ : Rat} {p q w : Int} (s : Paid r ξ η α β τ p q w) : Walk r ξ η α β (weight p q w*τ)
| join {ξ η α β μ ν i j : Rat} (a : Walk r ξ η α β i) (b : Walk r α β μ ν j) : Walk r ξ η μ ν (i+j)

theorem span (a : Walk r ξ η α β i) :
    α≤ξ ∧ η≤β ∧ β≤α ∧ 0≤i ∧ W r ξ η+2016*i≤W r α β := by
  induction a with
  | drift => grind
  | move s => exact details s
  | join => grind

theorem hold (r : Int) (a : η≤ξ) : Walk r ξ η ξ η 0 := .drift (by grind) (by grind) a (by grind)
theorem castWalk (a : Walk r ξ η α β i) (g : i=j) : Walk r ξ η α β j := by rwa [←g]
end E612.Dune
