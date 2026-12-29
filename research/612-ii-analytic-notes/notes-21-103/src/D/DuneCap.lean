import DuneRoute
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def edge (p : Int) := max 0 (9-p)
def side (r p q w : Int) (ξ η : Rat) :=
  ((q:Rat)-9)*(((q:Rat)-p)*ξ-p*((2*(q:Rat)-27)*r+η))≤
   (edge p:Rat)*(p*((2*(q:Rat)-27)*r)-((q:Rat)-p-w)*ξ)
def room (r p q w : Int) (ξ : Rat) :=
  ((q:Rat)-p-w)*ξ≤p*((2*(q:Rat)-27)*r)
def cell (r p q w : Int) (ξ η : Rat) :=
  0≤η ∧ η≤ξ ∧ side r p q w ξ η ∧ side r w q p η ξ ∧
  room r p q w ξ ∧ room r w q p η

theorem pairSide (d : Step r L x y z R p q w) (a : Kind p q w) :
    side r p q w x L := by
  have t:=d.first;have i:=d.triple;have j:=d.left;have k:=d.hp
  have u:=a.hq
  have v : (q-p)*x≤p*((2*q-27)*r+L+edge p) := by
    have :=congrArg (fun y=>p*y) i
    have :=congrArg (fun y=>p*y) j
    have :=Int.mul_nonneg (by omega : 0≤p) (by unfold edge;omega : 0≤edge p+p-9)
    grind
  have b:=Int.mul_le_mul_of_nonneg_left v (by omega : 0≤q-9)
  have f:=Int.mul_le_mul_of_nonneg_left (upperClip d a.loss).2.2.1 (by unfold edge;omega : 0≤edge p)
  have e : (q-9)*((q-p)*x-p*((2*q-27)*r+L))≤
      edge p*(p*((2*q-27)*r)-(q-p-w)*x) := by grind
  have :=Rat.intCast_le_intCast.mpr e
  unfold side;grind

theorem pairRoom (d : Step r L x y z R p q w) (a : Kind p q w) :
    room r p q w x := by
  have t:=(upperClip d a.loss).2.2.1
  have :=a.hq;have :=a.hp
  have :=Int.mul_nonneg (by omega : 0≤p) (by omega : 0≤q-9)
  have :=Rat.intCast_le_intCast.mpr (show (q-p-w)*x≤p*((2*q-27)*r) by grind)
  unfold room;grind

theorem inside (a : Kind p q w) (h : side r p q w ξ η) (j : room r p q w ξ)
    (b : α≤ξ) (d : η≤β) : side r p q w α β ∧ room r p q w α := by
  have :=Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt (factRat a).2.1)
  have :=Rat.mul_le_mul_of_nonneg_left d
    (show 0≤(p:Rat) by have :=Rat.intCast_le_intCast.mpr a.hp;grind)
  have e : (0:Rat)≤q-(p:Rat)-w := by
    have :=a.hq;have :=a.loss
    have :=Rat.intCast_le_intCast.mpr (by omega : 0≤q-p-w);grind
  have :=Rat.mul_le_mul_of_nonneg_left b e
  have :=Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left b e)
    (show (0:Rat)≤edge p by
      have :=Rat.intCast_le_intCast.mpr (by unfold edge;omega : 0≤edge p);grind)
  have k : ((q:Rat)-p)*α-p*((2*(q:Rat)-27)*r+β)≤((q:Rat)-p)*ξ-p*((2*(q:Rat)-27)*r+η) := by grind
  have :=Rat.mul_le_mul_of_nonneg_left k (show (0:Rat)≤q-(9:Rat) by
    have :=Rat.intCast_le_intCast.mpr a.hq;grind)
  unfold side room at *;grind

theorem contained (s : Paid r ξ η α β τ p q w) (a : α≤μ) (b : μ≤ξ)
    (c : η≤ν) (d : ν≤β) : cell r p q w μ ν := by
  obtain ⟨L,x,y,z,R,m,j,t,x1,y1,x2,y2⟩:=s.range
  have g:=inside s.kind (pairSide m s.kind) (pairRoom m s.kind) (α:=μ) (β:=ν) (by grind) (by grind)
  have i:=inside (reverseKind s.kind) (pairSide (flip m) (reverseKind s.kind)) (pairRoom (flip m) (reverseKind s.kind))
    (α:=ν) (β:=μ) (by grind) (by grind)
  have :=Rat.intCast_le_intCast.mpr m.hL;have :=s.side
  exact ⟨by grind,by grind,g.1,i.1,g.2,i.2⟩

end E612.Dune
