import SpruceExample
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t k A B C D X Y Z M : Int} {a u w v x y R L T : Seq} {i j n : Nat}

/-- Right payment B to C. A and D are the available alternatives. -/
def transfer (A B C D : Int) := min (min B C) (max 0 (max (B-A) (C-D)))

def safe (A B C D T : Int) :=
  0≤T ∧ T≤B ∧ T≤C ∧ (T=0 ∨ T+A≤B ∨ T+D≤C)

theorem secure (a : 0≤A) (b : 0≤B) (c : 0≤C) (d : 0≤D) :
    safe A B C D (transfer A B C D) := by
  unfold safe transfer;omega

theorem largest (a : safe A B C D X) : X≤transfer A B C D := by
  unfold safe at a;unfold transfer;omega

def hit (B R T L : Int) := max 0 (L+max R T-B)

theorem pressure {R L J P : Int}
    (h : safe A B C D P) (l : L≤A) (j : J≤D) (b : L+R≤B) (c : J+R≤C) (p : 0≤R) :
    hit B R P L + hit C R P J ≤ max 0 (P-R) := by
  unfold safe at h;unfold hit;omega

structure Fit (v R L : Seq) (n : Nat) : Prop where
  pv : per n v
  pr : per n R
  pl : per n L
  nr : ∀ i, 0≤R i
  nl : ∀ i, 0≤L i
  demand : ∀ i, R i+L i≤need v i
  reserve : ∀ i, R i+L (i+2)≤cash v (i+1)

def move (v : Seq) (i : Nat) :=
  transfer (cash v i) (need v (i+1)) (cash v (i+2)) (need v (i+3))

def shield (v T : Seq) (n : Nat) :=
  per n T ∧ ∀ i,safe (cash v i) (need v (i+1)) (cash v (i+2)) (need v (i+3)) (T i)

theorem special (p : per n v) : shield v (move v) n := by
  constructor
  · intro i;unfold move need cash
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,show i+n+3=i+3+n by omega,p,p,p,p]
  intro i
  exact secure (by unfold cash;omega) (by unfold need;omega) (by unfold cash;omega)
    (by unfold need;omega)


def rem (v T : Seq) (i : Nat) := v (i+3)-T (i+2)+T (i+1)

theorem parts (h : shield v T n) (i : Nat) :
    need (rem v T) i=need v (i+3)-T (i+2) ∧
    cash (rem v T) i=cash v (i+3)-T (i+1) ∧
    (0<rem v T i → 0<v (i+3)) := by
  have m:=h.2 (i+1);have l:=h.2 (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at m l
  unfold safe cash need at m l;unfold need cash rem;omega

theorem shiftPer (p : per n v) (k : Nat) : per n (fun i=>v (i+k)) := by
  intro i;dsimp;rw [show i+n+k=i+k+n by omega,p]

theorem leftOver (p : per n v) (h : shield v T n) : per n (rem v T) := by
  intro i;unfold rem
  rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,
      show i+n+3=i+3+n by omega,p,h.1,h.1]

theorem conserve (p : per n v) (h : shield v T n) :
    total (rem v T) 0 n=total v 0 n := by
  have eq (i j : Nat) :
      total (rem v T) i j=total v (i+3) j + T (i+1)-T (i+j+1) := by
    induction j generalizing i with
    | zero => simp [total]
    | succ j ih =>
      rw [total,total,ih,show i+1+3=i+3+1 by omega,show i+1+j=i+(j+1) by omega]
      unfold rem;rw [show i+1+1=i+2 by omega];omega
  rw [eq,around p,show 0+n+1=0+1+n by omega,h.1];omega


end E612.Willow
