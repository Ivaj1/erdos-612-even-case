import ChannelBudget
import BoxForms
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

open HalfCore (per Checks)
variable {a u0 : HalfCore.Seq} {i n : Nat} {h k : Int}

structure Word (r : Int) (n : Nat) (a u0 : HalfCore.Seq) : Prop where
  hr : 16≤r
  pos : 0<n
  pa : per n a
  pu : per n u0
  width : ∀ i, 1≤a i ∧ a i≤2*(27*r-9)
  inc : ∀ i, 0<u0 i
  tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u0 (i+1)
  cc : Checks r a u0

def light (r : Int) (a : HalfCore.Seq) (i : Nat) := a (i+1)+a i+9<14*r
def entry (u : HalfCore.Seq) (i : Nat) := u (i+1)=14 ∧ u (i+2)=13 ∧ u (i+3)=1
def nextLoss (u : HalfCore.Seq) (i : Nat) := u (i+1)=9 ∧ u (i+2)=16 ∧ u (i+3)=1
def level (u : HalfCore.Seq) (i : Nat) := u (i+1)+u (i+2)+u (i+3)-27

inductive Trace (r : Int) (a u : HalfCore.Seq) : Nat → Int → Prop where
 | stop {i : Nat} (x : light r a i) (z : light r a (i+3)) (e : entry u i) : Trace r a u i 1
 | go {i : Nat} {h : Int} (x : light r a i) (rest : Trace r a u (i+3) h) :
     Trace r a u i (level u i+h)

def ExistsTrace (r k : Int) : Prop :=
  ∃ (n : Nat) (a u : HalfCore.Seq) (i : Nat) (h : Int), Word r n a u ∧ Trace r a u i h ∧ h≤ -k
def ExistsTouch (r : Int) : Prop :=
  ∃ (n : Nat) (a u : HalfCore.Seq) (i : Nat), Word r n a u ∧
    light r a i ∧ light r a (i+3) ∧ light r a (i+6) ∧ entry u i ∧ nextLoss u (i+3)

theorem get (s : Word r n a u0) (l : light r a i) (b : light r a (i+3)) :
    Window 9 r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4)) (u0 (i+1)) (u0 (i+2)) (u0 (i+3)) ∧
    IntegerSide r (a (i+1)) (a i) (u0 (i+1)) (u0 (i+2)) (u0 (i+3)) := by
  have hr:=s.hr
  have v := HalfCore.fromChecks (r:=r) (by omega) s.pos s.pa s.pu s.inc s.tr s.cc
  have p1:=v.pair (i+1);have p2:=v.pair (i+2)
  have t1:=s.tr i;have t2:=s.tr (i+1);have t3:=s.tr (i+2)
  unfold light at l b
  simp only [Nat.add_assoc,Nat.reduceAdd] at p1 p2 t2 t3 b
  constructor
  · refine ⟨hr,(s.width _).1,(s.width _).1,(s.width _).1,(s.width _).1,(s.width _).1,
      s.inc _,s.inc _,s.inc _,by omega,by omega,by omega,by grind,by grind,?_,?_⟩
    all_goals unfold Mid.mark;omega
  intro g f _
  obtain ⟨K,v,e,hk,j⟩ := s.cc i
  rw [g] at e
  rw [g,f] at j
  exact ⟨K,by omega,by omega⟩

theorem litStart (v : Trace r a u0 i h) : light r a i := by cases v <;> assumption

theorem extract (s : Word r n a u0) (v : Trace r a u0 i h) : ∃ C D, Ends r (a (i+1)) (a i) C D h := by
  induction v with
  | @stop i l b e =>
    have w := (get s l b).1
    rw [e.1,e.2.1,e.2.2] at w
    exact ⟨_,_,.last w⟩
  | @go i h l v ih =>
    obtain ⟨C,D,y⟩ := ih
    have j := get s l (litStart v)
    exact ⟨C,D,.more j.1 j.2 y⟩

theorem necessary (hk : 0≤k) (v : ExistsTrace r k) : Coin (r-674-336*k) := by
  obtain ⟨n,a,u,i,h,s,p,l⟩ := v
  obtain ⟨C,D,j⟩ := extract s p
  exact need j hk l

theorem touchNeed (v : ExistsTouch r) : Coin (r-188) := by
  obtain ⟨n,a,u,i,s,h1,h2,h3,e,g⟩ := v
  have l := (get s h1 h2).1
  rw [e.1,e.2.1,e.2.2] at l
  obtain ⟨K,f,b⟩ := (get s h2 h3).2 g.1 g.2.1 g.2.2
  have fe := trigger l
  have d := exactSlack f b fe.1 fe.2.1
  simp only [Nat.add_assoc,Nat.reduceAdd,Int.sub_self,Int.mul_zero,Int.sub_zero] at d
  exact d
end E612.Channel
