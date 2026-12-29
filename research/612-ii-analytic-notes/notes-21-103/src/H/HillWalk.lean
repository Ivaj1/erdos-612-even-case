import HillPay
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

def diff (u : Harbor.Seq) (i : Nat) := u (i+1)+u (i+2)+u (i+3)-27
def earn (u : Harbor.Seq) (i : Nat) : Nat → Int
| 0 => 0
| j+1 => max 0 (diff u i)+earn u (i+3) j
def loss (u : Harbor.Seq) (i : Nat) : Nat → Int
| 0 => 0
| j+1 => max 0 (-diff u i)+loss u (i+3) j
def toward (r : Int) (a : Harbor.Seq) (i : Nat) := toll r (a (i+1)) (a i)
def away (r : Int) (a : Harbor.Seq) (i : Nat) := toll r (a i) (a (i+1))

theorem make (s : Word 9 r a u) (j : edge (chooseMark r a) i) :
    Step r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) := by
  have t := s.triple i
  have b := s.triple (i+1)
  have c := s.triple (i+2)
  have j0 := Harbor.pair s i
  have k := Harbor.pair s (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c k
  exact ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),
    by omega,by omega,by omega,j0,by grind,j.1,j.2⟩

theorem tally (s : Word 9 r a u) (i : Nat) :
    3*fee r u i=(3*(r:Rat)-1)*diff u i+((delta a (i+3):Rat)-delta a i) := by
  have t := s.triple i
  have b := s.triple (i+1)
  have c := s.triple (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c
  have := congrArg (fun n : Int => (n:Rat)) (show
    delta a (i+3)-delta a i=u (i+1)+u (i+3)-2*u (i+2) by unfold delta;simp only [Nat.add_assoc,Nat.reduceAdd];omega)
  unfold fee cost diff;grind

theorem telescope (s : Word 9 r a u) (i k : Nat) :
    3*charge (fee r u) i k=(3*(r:Rat)-1)*((earn u i k:Rat)-loss u i k)+
       ((delta a (i+3*k):Rat)-delta a i) := by
  induction k generalizing i with
  | zero => simp only [charge,earn,loss,Nat.mul_zero,Nat.add_zero];grind
  | succ k ih =>
    rw [charge,earn,loss,show i+3*(k+1)=i+3+3*k by omega]
    have := ih (i+3)
    have := tally s i
    have := congrArg (fun n : Int => (3*(r:Rat)-1)*n) (show
        diff u i=max 0 (diff u i)-max 0 (-diff u i) by omega)
    grind

theorem alone (s : Step r L x y z R p q w) (j : 28≤p+q+w) :
    0≤cost 9 r p q w ∨ (toll r x L=0 ∧ toll r z R=0) := by
  have := s.hp;have :=s.hw
  have := Int.mul_le_mul_of_nonneg_right s.hr (show 0≤p+q+w-27 by omega)
  unfold cost;simp only [show (3:Int)*9=27 by decide]
  by_cases e : 0≤r*(p+q+w-27)+9-q
  · exact Or.inl e
  have h : p=1 ∧ w=1 ∧ q=26 := by omega
  obtain ⟨rfl,rfl,rfl⟩:=h
  have := s.left;have :=s.right;have :=s.hy;have :=s.first;have :=s.last;have :=s.hr
  right;unfold toll goal cut;omega

theorem route (s : Word 9 r a u) (v : segment (chooseMark r a) i k) :
    away r a (i+3*k)-away r a i ≤25*earn u i k ∧
    (charge (fee r u) i k<0 → toward r a i+away r a (i+3*k)≤25*earn u i k) := by
  induction k generalizing i with
  | zero =>
    simp only [charge,earn,Nat.mul_zero,Nat.add_zero]
    exact ⟨by omega,by grind⟩
  | succ k ih =>
    obtain ⟨b,c⟩:=ih (tail v).2
    have g:=make s (tail v).1
    rw [charge,earn,show i+3*(k+1)=i+3+3*k by omega]
    by_cases j : u (i+1)+u (i+2)+u (i+3)≤27
    · have t : toward r a i=0 := free g j
      have d : away r a (i+3)=0 := free (flip g) (by omega)
      have f : 0≤away r a i := by unfold away toll;omega
      exact ⟨by omega,fun _ => by omega⟩
    have t : toward r a i-toward r a (i+3) ≤ 25*diff u i := more g (by omega)
    have d := more (flip g) (by omega)
    have d : away r a (i+3)-away r a i ≤ 25*diff u i := by unfold away diff;simp only [Nat.add_assoc,Nat.reduceAdd];omega
    refine ⟨by omega,fun h => ?_⟩
    rcases alone g (by omega) with f|⟨e,f⟩
    · have f : 0≤fee r u i := Rat.intCast_le_intCast.mpr f
      have := c (by grind)
      omega
    have : toward r a i=0 := e
    have : away r a (i+3)=0 := f
    omega

end E612.Hill
