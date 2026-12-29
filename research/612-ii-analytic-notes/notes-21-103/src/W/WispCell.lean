import WispFold
namespace E612.Wisp
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def wall (p q : Int) (ξ η : Rat) :=
  200*(((q:Rat)-p)*ξ-p*((2*(q:Rat)-27)+η))≤p*(Dune.edge p:Rat)
def usable (p q w : Int) (ξ η : Rat) :=
  room 1 p q w ξ ∧ room 1 w q p η ∧ wall p q ξ η ∧ wall w q η ξ

theorem side (d : 200≤r) (s : Step r L x y z R p q w) (t : Kind p q w)
    (a : (r:Rat)*ξ≤x) (b : (L:Rat)≤r*η) : wall p q ξ η := by
  have j:=s.triple;have h:=s.first;have g:=s.left;have i:=s.hp
  have f : (q-p)*x≤p*((2*q-27)*r+L+Dune.edge p) := by
    have :=congrArg (fun y=>p*y) j;have :=congrArg (fun y=>p*y) g
    have :=Int.mul_nonneg (by omega : 0≤p) (by unfold Dune.edge;omega : 0≤Dune.edge p+p-9)
    grind
  have e:=Int.mul_nonneg (show 0≤r-200 by omega) (Int.mul_nonneg
    (show 0≤p by omega) (show 0≤Dune.edge p by unfold Dune.edge;omega))
  have :=Rat.intCast_le_intCast.mpr f;have :=Rat.intCast_le_intCast.mpr e
  have :=Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt (factRat t).2.1)
  have :=Rat.mul_le_mul_of_nonneg_left b (Rat.intCast_le_intCast.mpr (show 0≤p by omega))
  unfold wall
  apply Rat.le_of_mul_le_mul_left _ (show (0:Rat)<r by have :=Rat.intCast_le_intCast.mpr d;grind)
  grind

theorem projection (d : 200≤r) (s : Paid r ξ η α β τ p q w)
    (a : α≤(r:Rat)*μ) (b : (r:Rat)*μ≤ξ) (c : η≤(r:Rat)*ν) (h : (r:Rat)*ν≤β) :
    usable p q w μ ν := by
  have pos : (0:Rat)<r := by have :=Rat.intCast_le_intCast.mpr d;grind
  have t:=Stair.cellScale pos (contained s a b c h)
  obtain ⟨L,x,y,z,R,m,j,g0,x1,y1,x2,y2⟩:=s.range
  exact ⟨t.2.2.2.2.1,t.2.2.2.2.2,side d m s.kind (by grind) (by grind),
    side d (flip m) (reverseKind s.kind) (by grind) (by grind)⟩

def atSite (ξ η : Rat) := 0≤η ∧ η≤ξ ∧ 2*ξ≤15 ∧ 6912≤W 1 ξ η
def edge (ξ η α β τ : Rat) :=
  (α≤ξ ∧ η≤β ∧ W 1 ξ η≤W 1 α β ∧ τ=0) ∨
  ∃ (p q w : Int) (i : Rat), Kind p q w ∧ 0≤i ∧ τ=weight p q w*i ∧
    ξ-α=((q:Rat)-w)*i ∧ β-η=((q:Rat)-p)*i ∧
    usable p q w ξ η ∧ usable p q w α β
end E612.Wisp
