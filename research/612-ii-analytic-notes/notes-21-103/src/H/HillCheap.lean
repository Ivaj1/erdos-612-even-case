import HillMargin
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

def easy (r : Int) (u : Harbor.Seq) (i : Nat) :=
  1≤diff u i ∧ 4*(diff u i:Rat)≤fee r u i
def front (r : Int) (a : Harbor.Seq) (i : Nat) := cut r (a (i+1)) (a i)
def rear (r : Int) (a : Harbor.Seq) (i : Nat) := cut r (a i) (a (i+1))

theorem rise (s : Step r L x y z R p q w) (u : 28≤p+q+w) :
    cut r R z-cut r x L ≤25*(p+q+w-27) := by
  have b := s.right;have l:=s.left;have hw:=s.hw;have hr:=s.hr
  have lo := low s
  have b1 : p+q+w=28 → 13≤p-w → L≤r+1 := by
    intro t f
    have := s.last
    have j := s.finish
    unfold sector at j
    have := s.triple
    have eq : w=1 := by omega
    have := s.last
    rw [eq] at this
    rcases (show q=12 ∨ q=13 by omega) with rfl|rfl <;> omega
  unfold cut
  omega


theorem near (s : Step r L x y z R p q w) (u : p+q+w=28) (b : 22≤q) :
    goal r≤cut r x L := by
  have :=s.hr;have :=s.hp;have :=s.hw;have :=s.hq;have :=s.hy
  have m : q*(x+z)≤(28-q)*(2*r*q-y) := by
    have := s.first;have :=s.last
    have := congrArg (fun n => n*y) u;have := congrArg (fun n => n*r*q) u;grind
  have := s.triple;have := s.hL;have :=s.hx;have :=s.hz;have :=s.left
  unfold cut goal
  rcases (show q=22 ∨ q=23 ∨ q=24 ∨ q=25 ∨ q=26 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega

theorem hard (s : Word 9 r a u) (j : edge (chooseMark r a) i)
    (b : 0≤diff u i) (h : ¬easy r u i) :
    goal r≤front r a i ∧ goal r≤rear r a (i+3) ∧ -16≤fee r u i := by
  have g:=make s j
  have := g.hp;have := g.hw;have :=g.hr
  have t := Int.mul_le_mul_of_nonneg_right s.hr b
  have c : fee r u i=((r*diff u i+9-u (i+2):Int):Rat) := by
    unfold fee cost diff;grind
  have a1 : -16≤fee r u i := by
    rw [c]
    have := Rat.intCast_le_intCast.mpr (show -16≤r*diff u i+9-u (i+2) by unfold diff at *;omega)
    grind
  refine ⟨?_,?_,a1⟩
  all_goals
    by_cases v : diff u i=0
    · have e := free g (by unfold diff at v;omega)
      have f := free (flip g) (by unfold diff at v;omega)
      unfold toll at e f
      first | (unfold front;omega) | (unfold rear;simp only [Nat.add_assoc,Nat.reduceAdd];omega)
    have d : r*diff u i+9-u (i+2)<4*diff u i := by
      by_cases y : 4*diff u i≤r*diff u i+9-u (i+2)
      · apply False.elim;apply h;refine ⟨by omega,?_⟩
        have := Rat.intCast_le_intCast.mpr y;grind
      omega
    have z : diff u i=1 ∧ 22≤u (i+2) := by unfold diff at *;omega
    have e := near g (by unfold diff at z;omega) z.2
    have f := near (flip g) (by unfold diff at z;omega) z.2
    first | exact e | exact f

end E612.Hill
