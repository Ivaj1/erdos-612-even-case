import Cycle
/-! A small algebraic tent on the sublattice of tripled widths. -/
namespace E612.Three
open Seams Mixed Charges Ledger
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C H : Int}

def rim (r A B : Int) := 4*max 0 (27*r-40-2*(A+B))
def wedge (r A B : Int) := min (13*(A-B))
  (min (A-B+4*max 0 (12*r-24-A-2*B)) (rim r A B))
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem signs (h : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤13*(A-B) ∧ wedge r A B≤rim r A B := by
  unfold wedge rim
  omega

theorem safe (hr : 16≤r) (ha : 1≤A) (hb : 1≤B) :
    -4*reserve r B A≤r*tent r A B ∧ r*tent r A B≤4*reserve r A B := by
  have bnd (X Y : Int) (p : 1≤X) (q : 1≤Y) :
      r*rim r X Y≤4*reserve r X Y := by
    have e : rim r X Y ≤ 4*max 0 (room2 r X Y-30) := by unfold rim room2; omega
    have := Seams.nn (show 0≤r by omega) (show 0≤4*max 0 (room2 r X Y-30)-rim r X Y by omega)
    have g : r*max 0 (room2 r X Y-30)≤reserve r X Y := by unfold reserve; omega
    grind
  have s := bnd A B ha hb
  have t := bnd B A hb ha
  rw [show rim r B A=rim r A B by unfold rim; omega] at t
  have e : -rim r A B≤tent r A B ∧ tent r A B≤rim r A B := by
    unfold tent
    split
    · have := signs (r:=r) (show B≤A by omega); omega
    have := signs (r:=r) (show A≤B by omega)
    unfold rim at *
    omega
  have := Int.mul_le_mul_of_nonneg_left e.1 (show 0≤r by omega)
  have := Int.mul_le_mul_of_nonneg_left e.2 (show 0≤r by omega)
  grind

theorem capPass (e : B≤A) (f : z≤R) (j : 0≤C)
    (t : 13*((R-z)-(A-B))≤C) (d : 3*(A-R)-9*(z-B)≤C)
    (h : 8*(A+B-R-z)≤C) : wedge r R z-wedge r A B≤C := by
  unfold wedge rim
  omega

theorem rough (s : Step r L x y z R p q w)
    (pp : 3≤p) (ww : 3≤w) (m : 30≤p+q+w) :
    tent r R z-tent r x L≤48*(p+q+w-27)-3*max 0 (q-9) := by
  have hq := (sum_pair s).1
  have a := s.left; have b := s.right
  unfold tent
  split <;> split
  · exact capPass (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have := signs (r:=r) (show z≤R by omega)
    have := signs (r:=r) (show x≤L by omega)
    omega
  · have := signs (r:=r) (show R≤z by omega)
    have := signs (r:=r) (show L≤x by omega)
    omega
  have t := capPass (r:=r) (A:=z) (B:=R) (R:=L) (z:=x)
    (C:=48*(p+q+w-27)-3*max 0 (q-9))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

theorem idle (s : Step r L x y z R p q w) (m : p+q+w=27)
    (hq : 15≤q) (pp : 3≤p) (ww : 3≤w) :
    tent r R z-tent r x L≤ -3*(q-9) := by
  obtain ⟨_,_,_,v⟩ := sum_pair s
  have hp := s.hp; have hw := s.hw; have hr := s.hr
  have hx := s.hx; have hz := s.hz; have hl := s.hL; have hf := s.hR
  have a := s.left; have b := s.right
  have tight : x+z≤12*r-24 := by
    by_cases e : q≤16
    · rcases (show q=15 ∨ q=16 by omega) with rfl|rfl
      · rw [show p+w=12 by omega] at v; omega
      rw [show p+w=11 by omega] at v; omega
    have t := Seams.nn (show 0≤27-q by omega) (show 0≤q-9 by omega)
    have t' := Seams.nn (show 0≤2*q-27 by omega)
      (show 0≤12*r-24-(27-q)*r by
        have := Seams.nn (show 0≤q-17 by omega) (show 0≤r by omega); grind)
    have w : (2*q-27)*(x+z)≤(27-q)*((2*q-27)*r+9-q) := by rw [show p+w=27-q by omega] at v; grind
    apply Int.le_of_mul_le_mul_left _ (show 0<2*q-27 by omega)
    grind
  unfold tent wedge rim
  split <;> split <;> omega
end E612.Three
