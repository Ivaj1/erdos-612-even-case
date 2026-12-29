import SeaSweep
namespace E612.Sound
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def gap (p q w : Int) : Rat := (q:Rat)-p-w
def rock (r q : Int) : Rat := (2*(q:Rat)-27)*r+9-q
def price (p q w : Int) : Rat := 27-(p:Rat)-q-w
def slope (p q w : Int) : Rat := 2*(q:Rat)-p-w
def drift (p q w : Int) : Rat := 10*((q:Rat)-p)-((q:Rat)-w)

def top (r p q w : Int) (ξ η : Rat) : Prop :=
  gap p q w*(ξ+10*η)≤11*p*rock r q
def bottom (r p q w : Int) (ξ : Rat) : Prop :=
  gap p q w*(ξ+((q:Rat)-w))≤((p:Rat)+10*w)*rock r q

theorem signs (h : Kind p q w) :
    0<gap p q w ∧ 0<price p q w ∧ 0<slope p q w ∧ 0<drift p q w ∧
    drift p q w≤10*slope p q w := by
  obtain ⟨_,_,_,_⟩:=h
  have :=Rat.intCast_lt_intCast.mpr (by omega : 0<q-p-w)
  have :=Rat.intCast_lt_intCast.mpr (by omega : 0<27-p-q-w)
  have :=Rat.intCast_lt_intCast.mpr (by omega : 0<2*q-p-w)
  have :=Rat.intCast_lt_intCast.mpr (by omega : 0<10*(q-p)-(q-w))
  have :=Rat.intCast_le_intCast.mpr (by omega : 10*(q-p)-(q-w)≤10*(2*q-p-w))
  unfold gap price slope drift
  grind

structure Pulse (r p q w : Int) (ξ η α β τ : Rat) : Prop where
  kind : Kind p q w
  duration : 0≤τ
  left : top r p q w ξ η
  right : bottom r p q w α
  up : α-ξ=drift p q w*τ
  down : η-β=slope p q w*τ
  side : 0≤β

inductive Track (r : Int) : Rat → Rat → Rat → Rat → Rat → Prop where
 | rest {ξ η α β : Rat} (l : ξ≤α) (d : β≤η) (e : 0≤β) : Track r ξ η α β 0
 | pay {p q w : Int} {ξ η α β τ : Rat} (s : Pulse r p q w ξ η α β τ) :
     Track r ξ η α β (price p q w*τ)
 | join {ξ η α β μ ν i j : Rat} (a : Track r ξ η α β i) (b : Track r α β μ ν j) :
     Track r ξ η μ ν (i+j)

theorem castTrack (a : Track r ξ η α β i) (b : i=j) : Track r ξ η α β j := by rwa [←b]

theorem span (a : Track r ξ η α β i) : ξ≤α ∧ β≤η ∧ 0≤β ∧ 0≤i := by
  induction a with
  | rest => grind
  | pay s =>
    obtain ⟨_,b,c,d,_⟩:=signs s.kind
    have :=Rat.mul_nonneg (Rat.le_of_lt b) s.duration
    have :=Rat.mul_nonneg (Rat.le_of_lt c) s.duration
    have :=Rat.mul_nonneg (Rat.le_of_lt d) s.duration
    have :=s.up;have :=s.down;have :=s.side
    grind
  | join => grind

def W (x L : Int) := (x:Rat)+10*L
def diff (x L : Int) := (x:Rat)-L

theorem piece (s : Step r L x y z R p q w) (g : Kind p q w)
    (ht : 0≤τ) (h1 : τ≤1) (a : α=W x L+drift p q w*τ)
    (b : β=diff x L-slope p q w*τ) (d : 0≤β) :
    Pulse r p q w (W x L) (diff x L) α β τ := by
  obtain ⟨_,_,u,v,_⟩:=upperClip s g.loss
  refine ⟨g,ht,?_,?_,by grind,by grind,d⟩
  · have :=Rat.intCast_le_intCast.mpr u
    unfold top W diff gap rock;grind
  have h : α+((q:Rat)-w)≤(x:Rat)+10*z := by
    have :=congrArg (fun t : Int => (t:Rat)) s.left
    have :=Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (signs g).2.2.2.1)
    unfold drift W at *;grind
  have :=Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (signs g).1)
  have :=Rat.intCast_le_intCast.mpr u
  have :=Rat.intCast_le_intCast.mpr v
  unfold bottom gap rock at *;grind
end E612.Sound
