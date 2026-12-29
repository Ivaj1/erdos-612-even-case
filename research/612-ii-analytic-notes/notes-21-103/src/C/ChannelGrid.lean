import ChannelWord
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

open HalfCore (per Checks)
open Boxes (Forms)
variable {i n : Nat} {h k C D K a0 b0 : Int}


structure Row where
  l : Int
  x : Int
  y : Int
  v : Int
  p : Int
  q : Int

def degree (r : Int) : Int := 27*r-9
def layer (t : Row) (k : Nat) : Int :=
  if k=0 then t.l else if k=1 then t.x else t.y
def amount (t : Row) (k : Nat) : Int :=
  if k=0 then t.v else if k=1 then t.p else t.q
def seq (f : Nat → Row) (i : Nat) := layer (f (i/3)) (i%3)
def inc (f : Nat → Row) (i : Nat) := amount (f (i/3)) (i%3)
def repeatRows (n : Nat) (g : Nat → Row) (i : Nat) := g (i%n)

structure Joined (r : Int) (t u : Row) : Prop where
  low : 1≤t.l ∧ 1≤t.x ∧ 1≤t.y
  high : t.l≤2*degree r ∧ t.x≤2*degree r ∧ t.y≤2*degree r
  pos : 0<t.v ∧ 0<t.p ∧ 0<t.q
  sum : t.l+t.x+t.y=degree r+t.p ∧ t.x+t.y+u.l=degree r+t.q ∧ t.y+u.l+u.x=degree r+u.v
  left : ∃ j, Forms r t.l t.x t.y t.v t.p t.q j
  center : ∃ j, Forms r t.x t.y u.l t.p t.q u.v j
  right : ∃ j, Forms r t.y u.l u.x t.q u.v u.p j

variable {f g : Nat → Row}
theorem unfoldRows (f : Nat → Row) (i : Nat) :
    seq f (3*i)=(f i).l ∧ seq f (3*i+1)=(f i).x ∧ seq f (3*i+2)=(f i).y ∧
    inc f (3*i)=(f i).v ∧ inc f (3*i+1)=(f i).p ∧ inc f (3*i+2)=(f i).q := by
  unfold seq inc layer amount
  rw [show 3*i/3=i by omega,show (3*i+1)/3=i by omega,show (3*i+2)/3=i by omega,
    show (3*i)%3=0 by omega,show (3*i+1)%3=1 by omega,show (3*i+2)%3=2 by omega]
  simp

theorem index3 (j : Nat) : ∃ i : Nat, j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := ⟨j/3,by omega⟩

theorem realize (hr : 16≤r) (hn : 0<n) (p : ∀ i, f (i+n)=f i) (j : ∀ i, Joined r (f i) (f (i+1))) :
    Word r (3*n) (seq f) (inc f) := by
  have nn : 0<3*n := by omega
  have aa : per (3*n) (seq f) := by
    intro i
    unfold seq
    rw [show (i+3*n)/3=i/3+n by omega,p,show (i+3*n)%3=i%3 by omega]
  have uu : per (3*n) (inc f) := by
    intro i
    unfold inc
    rw [show (i+3*n)/3=i/3+n by omega,p,show (i+3*n)%3=i%3 by omega]
  have cap (l : Nat) : (1≤seq f l ∧ seq f l≤2*degree r) ∧ 0<inc f l := by
    obtain ⟨i,a⟩ := index3 l
    obtain ⟨lo,hi,pos,_⟩ := j i
    have := unfoldRows f i
    rcases a with rfl|rfl|rfl <;> omega
  have ct (l : Nat) :
      seq f l+seq f (l+1)+seq f (l+2)=9*(3*r-1)+inc f (l+1) ∧
      ∃ k, Forms r (seq f l) (seq f (l+1)) (seq f (l+2)) (inc f l) (inc f (l+1)) (inc f (l+2)) k := by
    obtain ⟨i,a⟩ := index3 l
    obtain ⟨_,_,_,su,e1,e2,e3⟩ := j i
    unfold degree at su
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := unfoldRows f i
    obtain ⟨u1,u2,u3,u4,u5,u6⟩ := unfoldRows f (i+1)
    rcases a with rfl|rfl|rfl
    · rw [a1,a2,a3,a4,a5,a6];exact ⟨by omega,e1⟩
    · rw [show 3*i+1+1=3*i+2 by omega,show 3*i+1+2=3*(i+1) by omega,a2,a3,u1,a5,a6,u4]
      exact ⟨by omega,e2⟩
    · rw [show 3*i+2+1=3*(i+1) by omega,show 3*i+2+2=3*(i+1)+1 by omega,a3,u1,u2,a6,u4,u5]
      exact ⟨by omega,e3⟩
  exact ⟨hr,nn,aa,uu,fun l => (cap l).1,fun l => (cap l).2,fun l => (ct l).1,
    (Boxes.exactRelax nn aa uu (fun l => (cap l).1.1) (fun l => (cap l).2)).mpr (fun l => (ct l).2)⟩

theorem circle (hr : 16≤r) (hn : 0<n) (j : ∀ i, i+1<n → Joined r (g i) (g (i+1)))
    (l : Joined r (g (n-1)) (g 0)) :
    Word r (3*n) (seq (repeatRows n g)) (inc (repeatRows n g)) := by
  apply realize hr hn
  · intro i;unfold repeatRows;rw [Nat.add_mod_right]
  intro i;unfold repeatRows
  have l0 := Nat.mod_lt i hn
  rw [show (i+1)%n=(i%n+1)%n by rw [Nat.mod_add_mod]]
  by_cases h : i%n+1<n
  · rw [Nat.mod_eq_of_lt h];exact j _ h
  rw [show i%n=n-1 by omega,show n-1+1=n by omega,Nat.mod_self]
  exact l
end E612.Channel
