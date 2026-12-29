import BridgeBill
namespace E612.Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g α β : Nat → Rat}



def lend (r x : Int) : Rat := if x≤13*r then 1 else 1/2
def before (r : Int) (a : Harbor.Seq) (i : Nat) := lend r (a (i+1))
def after (r : Int) (a : Harbor.Seq) (i : Nat) := lend r (a (i+3))

theorem safe (s : Word 9 r a u) :
    Split (chooseMark r a) (before r a) (after r a) := by
  intro i
  unfold before after lend
  refine ⟨by split <;> grind,by split <;> grind,?_⟩
  intro h1 h5
  have t := s.triple (i+1)
  have e := s.triple (i+4)
  have f := s.hu (i+1)
  have b := s.hu (i+4)
  unfold chooseMark sector at *
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  have : 13*r<a (i+3) := by omega
  have : 13*r<a (i+4) := by omega
  split <;> split <;> grind

theorem paid (s : Word 9 r a u) (gp : Period n g)
    (h : Flex (before r a) (after r a) 9 r a u (chooseMark r a) g)
    (d : Period n a) (c : Period n u) : (n:Rat)*9*r≤sum n (widths a) := by
  obtain ⟨w,bc,m⟩:=choice s d
  have l : Period n (before r a) := by intro i;unfold before;rw [show i+n+1=i+1+n by omega,d]
  have r0 : Period n (after r a) := by intro i;unfold after;rw [show i+n+3=i+3+n by omega,d]
  exact meanFlex (safe s) l r0 s w bc m gp h d c

theorem release (hr : 16≤r) (hp : 1≤p) (hq : 1≤q)
    (first : q*x+p*y≤2*r*p*q) (hx : 1≤x) (hy : 1≤y)
    (side : 27*r-9≤2*(x+y)) :
    single 9 r x y z p q w ≤ part (lend r x) 9 r x y z p q w := by
  have := unmarked (T:=9) hr hp hq (by unfold Harbor.lit;omega) first hx hy
  unfold single part lend;split <;> grind

end E612.Bridge
