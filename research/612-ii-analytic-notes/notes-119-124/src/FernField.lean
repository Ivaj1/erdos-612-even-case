import FernDrift
namespace E612.Fern
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

structure Field (r : Int) (aa uu lev : HalfCore.Seq) : Prop where
  hr : 16≤r
  pos : ∀ i, 1≤aa i
  up : ∀ i, 1≤uu i
  cap : ∀ i, aa i≤2*r*uu i
  tri : ∀ i, aa i+aa (i+1)+aa (i+2)=27*r-9+uu (i+1)
  pair : ∀ i, 1≤i → aa i*uu (i+1)+aa (i+1)*uu i≤2*r*uu i*uu (i+1)
  adv : ∀ i, lev (i+1)=lev i+(2*r-1)*(360*(aa (i+1)-9*r))

def book (r : Int) (aa uu lev : HalfCore.Seq) (i : Nat) :=
  lev i+value r (aa i) (aa (i+1)) (uu i)

theorem setup {aa uu : HalfCore.Seq} (hr : 16≤r) (e : Input r 9 n aa uu) :
    Field r aa uu (Height aa r 9 (120*(2*r-1))) := by
  obtain ⟨w,f,h⟩:=inputWalk (nineWide hr) e
  have key (i : Nat) : (w (i+1)).u=uu (i+1) := by
    have t:=(h.check i).2.1; rw [f,f,f] at t
    have :=e.rule i;omega
  refine ⟨hr,fun i=>(e.size i).1,e.pos,?_,fun i=>by have :=e.rule i;omega,?_,?_⟩
  · intro i
    let j:=i+n-1
    have ji : j+1=i+n := by have :=e.len;unfold j;omega
    have d:=h.good (j+1)
    have :=Int.mul_le_mul_of_nonneg_right d.2.2.2.2.1 (show 0≤(w (j+1)).u by have :=d.2.2.1;omega)
    have v : (w (j+1)).a≤2*r*(w (j+1)).u:=by have :=d.2.2.2.2.2.2;omega
    rw [key,f,ji,e.width,e.delta] at v;exact v
  · intro i ip
    have z:=Ash.pair (h.check (i-1)) (h.check (i-1+1))
    rw [show i-1+1=i by omega, show i-1+2=i+1 by omega, f, f] at z
    have j : (w i).u=uu i:=by simpa only [show i-1+1=i by omega] using key (i-1)
    rw [j,key] at z
    exact z
  intro i;rw [difference];grind

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field r aa uu lev)
include e

theorem next3 (i : Nat) :
    lev (i+3)=lev i+(2*r-1)*(360*(uu (i+2)-9)) := by
  rw [e.adv (i+2),e.adv (i+1),e.adv i]
  have :=e.tri (i+1);simp only [Nat.add_assoc,Nat.reduceAdd] at this
  rw [show uu (i+2)=aa (i+1)+aa (i+2)+aa (i+3)-27*r+9 by omega]
  grind

theorem next2 (i : Nat) :
    lev (i+2)=lev i+(2*r-1)*(360*(9*r-aa i+uu (i+1)-9)) := by
  rw [e.adv (i+1),e.adv i]
  have :=e.tri i
  rw [show uu (i+1)=aa i+aa (i+1)+aa (i+2)-27*r+9 by omega]
  grind

theorem turn (i : Nat) :
    aa (i+3)=aa i+uu (i+2)-uu (i+1) := by
  have :=e.tri i;have :=e.tri (i+1);simp only [Nat.add_assoc,Nat.reduceAdd] at this;omega

theorem bridge (i : Nat) (p0 : 1≤i)
    (h : broad r (aa i)) (g : broad r (aa (i+3))) :
    book r aa uu lev i ≤ book r aa uu lev (i+3) := by
  have j:=e.pair i p0;have k:=e.pair (i+1) (by omega);have l:=e.pair (i+2) (by omega)
  have t : Spin r (2*r-1) (r+4-aa i) (r+4-aa (i+3)) (aa (i+1)) (aa (i+2))
      (aa (i+4)) (uu (i+1)) (uu (i+2)) (uu i) (uu (i+3)) := by
    have :=e.pos i;have :=e.pos (i+3)
    refine ⟨e.hr,rfl,e.pos _,e.pos _,e.pos _,e.up _,e.up _,e.up _,e.up _,by omega,
      by omega,h,g,?_,?_,?_,?_,?_,?_⟩
    · have :=turn e i;omega
    · have :=e.tri (i+1);simp only [Nat.add_assoc,Nat.reduceAdd] at this;omega
    · have :=turn e (i+1);simp only [Nat.add_assoc,Nat.reduceAdd] at this;omega
    all_goals grind
  have x:=clip t
  rw [show r+4-(r+4-aa i)=aa i by omega,
      show r+4-(r+4-aa (i+3))=aa (i+3) by omega] at x
  unfold book;rw [next3 e i];grind
end E612.Fern
