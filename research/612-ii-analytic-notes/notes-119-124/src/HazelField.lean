import HazelSix
namespace E612.Hazel
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

structure Field (aa uu lev : HalfCore.Seq) : Prop where
  size : ∀ i, aa i≤700
  pos : ∀ i, 1≤aa i
  up : ∀ i, 1≤uu i
  cap : ∀ i, aa i≤24*uu i
  tri : ∀ i, aa i+aa (i+1)+aa (i+2)=350+uu (i+1)
  pair : ∀ i, 1≤i → aa i*uu (i+1)+aa (i+1)*uu i≤24*uu i*uu (i+1)
  adv : ∀ i, lev (i+1)=lev i+(30912*(aa (i+1)-120))

def book (aa uu lev : HalfCore.Seq) (i : Nat) :=
  lev i+value (aa i) (aa (i+1)) (uu i)

theorem setup {aa uu : HalfCore.Seq} (e : Input 12 10 n aa uu) :
    Field aa uu (Height aa 12 10 10304) := by
  obtain ⟨w,f,h⟩:=inputWalk perfect e
  have key (i : Nat) : (w (i+1)).u=uu (i+1) := by
    have t:=(h.check i).2.1; rw [f,f,f] at t
    have :=e.rule i;omega
  refine ⟨fun i=>by have :=(e.size i).2;omega,fun i=>(e.size i).1,e.pos,?_,fun i=>by have :=e.rule i;omega,?_,?_⟩
  · intro i
    let j:=i+n-1
    have ji : j+1=i+n := by have :=e.len;unfold j;omega
    have d:=h.good (j+1)
    have :=Int.mul_le_mul_of_nonneg_right d.2.2.2.2.1 (show 0≤(w (j+1)).u by have :=d.2.2.1;omega)
    have v : (w (j+1)).a≤24*(w (j+1)).u:=by have :=d.2.2.2.2.2.2;omega
    rw [key,f,ji,e.width,e.delta] at v;exact v
  · intro i ip
    have z:=Ash.pair (h.check (i-1)) (h.check (i-1+1))
    rw [show i-1+1=i by omega, show i-1+2=i+1 by omega, f, f] at z
    have j : (w i).u=uu i:=by simpa only [show i-1+1=i by omega] using key (i-1)
    rw [j,key] at z
    exact z
  intro i;rw [difference];grind

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field aa uu lev)
include e

theorem next3 (i : Nat) :
    lev (i+3)=lev i+(30912*(uu (i+2)-10)) := by
  rw [e.adv (i+2),e.adv (i+1),e.adv i]
  have :=e.tri (i+1);simp only [Nat.add_assoc,Nat.reduceAdd] at this
  rw [show uu (i+2)=aa (i+1)+aa (i+2)+aa (i+3)-350 by omega]
  grind

theorem next2 (i : Nat) :
    lev (i+2)=lev i+(30912*(120-aa i+uu (i+1)-10)) := by
  rw [e.adv (i+1),e.adv i]
  have :=e.tri i
  rw [show uu (i+1)=aa i+aa (i+1)+aa (i+2)-350 by omega]
  grind

theorem turn (i : Nat) :
    aa (i+3)=aa i+uu (i+2)-uu (i+1) := by
  have :=e.tri i;have :=e.tri (i+1);simp only [Nat.add_assoc,Nat.reduceAdd] at this;omega

theorem bridge (i : Nat) (p0 : 1≤i)
    (h : aa i≤20) (g : aa (i+3)≤20) :
    book aa uu lev i ≤ book aa uu lev (i+3) := by
  have j:=e.pair i p0;have k:=e.pair (i+1) (by omega);have l:=e.pair (i+2) (by omega)
  have t : Spin (5-aa i) (5-aa (i+3)) (aa (i+1)) (aa (i+2))
      (aa (i+4)) (uu (i+1)) (uu (i+2)) (uu i) (uu (i+3)) := by
    have :=e.pos i;have :=e.pos (i+3)
    refine ⟨e.pos _,e.pos _,e.pos _,e.up _,e.up _,e.up _,e.up _,by omega,
      by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
    · have :=turn e i;omega
    · have :=e.tri (i+1);simp only [Nat.add_assoc,Nat.reduceAdd] at this;omega
    · have :=turn e (i+1);simp only [Nat.add_assoc,Nat.reduceAdd] at this;omega
    all_goals grind
  have x:=clip t
  rw [show 5-(5-aa i)=aa i by omega,
      show 5-(5-aa (i+3))=aa (i+3) by omega] at x
  unfold book;rw [next3 e i];grind

theorem peak (i : Nat) :
    Peak (aa (i+1)) (aa (i+3)) (uu (i+1)) (uu (i+2)) (uu (i+3)) := by
  have k:=e.pair (i+1) (by omega);have l:=e.pair (i+2) (by omega)
  have d:=e.tri (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at k l d
  rw [show aa (i+2)=350+uu (i+2)-aa (i+1)-aa (i+3) by omega] at k l
  exact ⟨e.pos _,e.pos _,e.up _,e.up _,e.up _,by grind,by grind⟩
end E612.Hazel
