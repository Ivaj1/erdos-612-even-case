import BridgeOuter
namespace E612.Bridge
open Harbor Endpoint Pilot
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {A B i j k : Int}


def sector (r A B : Int) : Prop :=
  A+B≤14*r-9 ∧ 2*A+B≤27*r-9 ∧ A+2*B≤27*r-9
def chooseMark (r : Int) (a : Harbor.Seq) (i : Nat) := sector r (a (i+1)) (a i)

theorem choice (s : Word 9 r a u) (d : Period n a) :
    Apart (chooseMark r a) ∧ Covers 9 r a (chooseMark r a) ∧ Period n (chooseMark r a) := by
  refine ⟨?_,?_,?_⟩
  · intro i b
    have := s.triple i
    have := s.hu i
    have := s.triple (i+1)
    have := s.hu (i+1)
    unfold chooseMark sector at *
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega
  · intro i b
    have := s.hr;have := s.ha i;have := s.ha (i+1)
    unfold mark lit at b; unfold chooseMark sector; omega
  intro i; unfold chooseMark; rw [show i+n+1=i+1+n by omega,d,d]

def gate (r A B : Int) :=
  min (14*r-7-A-B) (min (27*r-25-2*A-B) ((27*r-A-2*B)/2))

theorem bound (a : Window 9 r L x y z R p q w) (out : ¬sector r x L) :
    gate r R z ≤ p+w-1+max 0 (q-19) := by
  have := a.left
  have := a.right
  have := a.hw
  have := (enough a).1
  unfold gate
  unfold sector at out
  omega

theorem upgrade {K : Rat} (P V : Int) (h6 : 6≤j)
    (hp : P≤V+max 0 (j-19)) (m : 3*T≤V+j) (hh : K≤729) :
    costQ T P K (optimum T P K) ≤ costQ T V K j := by
  by_cases l : j≤19
  · have := best T P h6 hh
    have := Rat.intCast_le_intCast.mpr (show P≤V by omega)
    unfold costQ at *;simp only [Rat.max_def] at *;grind
  have ja : 20≤(j:Rat) := Rat.intCast_le_intCast.mpr (show 20≤j by omega)
  have pre := best T P (q:=19) (by decide) hh
  have := nn (show 0≤(j:Rat)-19 by grind) (show 0≤2*(19:Rat)*j-K by grind)
  have := scissor 19 j 2 K (by decide +kernel) (by grind) (by grind)
  have := Rat.intCast_le_intCast.mpr (show P+19≤V+j by omega)
  have := Rat.intCast_le_intCast.mpr m
  unfold costQ at *;simp only [Rat.max_def] at *;grind
end E612.Bridge
