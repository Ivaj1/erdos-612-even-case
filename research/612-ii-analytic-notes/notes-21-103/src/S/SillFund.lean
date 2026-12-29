import SillWalk
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem enough (g : 2*A≤15*r)
    (u : ∀ ξ η τ, Walk r A B ξ η τ → 2*τ≤b) : funded r A B b := by
  intro C D k N o y z R p q w s f l
  have x:=Dune.path s g
  have a:=Rat.intCast_le_intCast.mp (span x).2.2.1
  unfold Sea.bill
  split
  · obtain ⟨_,t⟩:=lastMove f.toStep (by omega) a l
    have h:=u _ _ _ (.join x t)
    unfold weight at h;grind
  have :=u _ _ _ x
  have :=Rat.intCast_le_intCast.mpr (by omega : 0≤p+q+w-27)
  grind

def tail (r A B b : Int) :=
  626*r≤1045*b ∧ (1045*8064+2016*313)*r≤1045*(Crest.H r A B+1008*b)
def front (r A B b : Int) := SafeAt r A B ((b:Rat)/2)
def test (r A B b : Int) := front r A B b ∨ tail r A B b

theorem paid (d : 16≤r) (g : 2*A≤15*r) (f : test r A B b) : funded r A B b := by
  have i:=Rat.intCast_le_intCast.mpr g
  have e:=Rat.div_mul_cancel (a:=(b:Rat)) (b:=2) (by decide)
  apply enough g
  intro ξ η τ s
  rcases f with t|⟨a,c⟩
  · have :=paidWalk d (by grind) s t;grind
  have :=Rat.intCast_le_intCast.mpr a
  unfold Crest.H at c
  have :=Rat.intCast_le_intCast.mpr c
  have l:=extended d (by grind) s (ι:=(b:Rat)/2) (by grind) (by rw [exactW];grind)
  grind

theorem high (d : 16≤r) (g : Crest.zone r A B) (h : 626*r≤1045*b) :
    funded r A B b := by
  have :=g.2;exact paid d g.1 (Or.inr ⟨h,by omega⟩)
end E612.Sill
