import Links
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

open Charges Mixed
open scoped Classical

theorem unspent (s : Word r a u) (i k : Nat)
    (clear : ∀ t, t<k → ¬mark r a (i+t+1)) :
    0≤sumAt (E r a u) i k := by
  induction k with
  | zero => simp [sumAt]
  | succ k ih =>
    have z := ih (fun t e => clear t (by omega))
    have c := unmarked s.hr (s.hu (i+k)) (s.hu (i+k+1)) (clear _ (by omega : k<k+1))
      (pair s (i+k)) (s.ha _) (s.ha _)
    rw [endAt]
    exact Rat.add_nonneg z c

theorem intact (s : Word r a u) (h : Hole r a i k) :
    claim r a u i + claim r a u (i+k+1) ≤ costAll r a u i (k+4) := by
  have f (l : Nat) (a1 : 1≤l) (a2 : l≤2) : 0≤sumAt (E r a u) (i+l) k := by
    apply unspent s
    intro t b
    rw [show i+l+t+1=i+(l+t+1) by omega]
    exact h.middle _ (by omega) (by omega)
  have := f 1 (by omega) (by omega);have := f 2 (by omega) (by omega)
  rw [exactGap s h]
  grind

def twist (a : Ledger.Seq) (i n : Nat) := diff a (i+n)-diff a i
def room (r : Int) (a : Ledger.Seq) (i n : Nat) :=
  reserve r (a i) (a (i+1))+reserve r (a (i+n+1)) (a (i+n))

theorem fallback (s : Word r a u) (h : Hole r a i k) :
    room r a i (k+4)≤4*((3*r-1)*rent u i (k+4)+twist a i (k+4)) := by
  have z := intact s h
  have x := bottom s i;have y := bottom s (i+k+1)
  have b := h.start
  have c : mark r a (i+k+1+3) := by rw [show i+k+1+3=i+(k+4) by omega];exact h.finish
  have d := h.middle 3 (by omega) (by omega)
  have g : ¬mark r a (i+k+1) := by rw [show i+k+1=i+(k+1) by omega];exact h.middle _ (by omega) (by omega)
  simp only [lower,ite_eq_left b,ite_eq_right d] at x
  simp only [lower,ite_eq_right g,ite_eq_left c] at y
  rw [gross s] at z
  have pos : 0 < Charges.rate r := by
    have ep := (scaling s.hr).1
    have := Rat.mul_pos ep ep
    unfold Charges.rate;grind
  apply Rat.intCast_le_intCast.mp
  apply Rat.le_of_mul_le_mul_left _ pos
  unfold room twist
  rw [show i+(k+4)+1=i+k+1+4 by omega,show i+(k+4)=i+k+1+3 by omega] at *
  grind

theorem congruent (s : Word r a u) (i k : Nat) :
    rent u i k = twist a i k + 3*(HalfCore.total a (i+1) k-9*r*(k:Int)) := by
  induction k generalizing i with
  | zero => simp [rent,HalfCore.total,twist]
  | succ k ih =>
    have := ih (i+1)
    have g := s.triple i
    unfold rent twist diff at *
    rw [HalfCore.total,HalfCore.total,Int.natCast_succ,show i+(k+1)=i+1+k by omega]
    rw [show i+1+1=i+2 by omega] at *
    grind

theorem rounded (s : Word r a u) (h : Hole r a i k) (b : Int)
    (mod3 : (b-twist a i (k+4))%3=0)
    (hard : 4*((3*r-1)*(b-3)+twist a i (k+4)) < room r a i (k+4)) :
    b≤rent u i (k+4) := by
  have hm := congruent s i (k+4)
  have hr := s.hr
  have t := fallback s h
  by_cases c : rent u i (k+4)≤b-3
  · have := Int.mul_le_mul_of_nonneg_left c (show 0≤3*r-1 by omega); grind
  omega

theorem eight (s : Word r a u) (h : Hole r a i k) : -8≤rent u i (k+4) := by
  have hr := s.hr
  have c := fallback s h
  have e (x y : Int) : 0≤reserve r x y := by
    have := Seams.nn (show 0≤r by omega) (show 0≤max 0 (room2 r x y-30) by omega)
    unfold reserve;omega
  have := e (a i) (a (i+1));have := e (a (i+(k+4)+1)) (a (i+(k+4)))
  have y := h.start; have t := h.finish
  have := s.ha (i+1);have := s.ha (i+(k+4))
  unfold mark lit at y t
  unfold room twist diff at c
  by_cases d : rent u i (k+4)≤ -9
  · have := Int.mul_le_mul_of_nonneg_left d (show 0≤3*r-1 by omega)
    grind
  omega
end E612.Spacing
