import ShiftSlope
namespace E612.Shift
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

def hard (p q w : Int) : Prop :=
    (q=15 ∧ ((p=10 ∧ w=1) ∨ (p=9 ∧ w=2))) ∨
    (q=16 ∧ ((p=9 ∧ w=1) ∨ (p=8 ∧ w=2))) ∨
    (q=17 ∧ ((p=8 ∧ w=1) ∨ (p=7 ∧ w=2))) ∨ (q=18 ∧ p=7 ∧ w=1)

theorem ceiling (s : Jump r L x y z R p q w)
    (h : p+q+w≤27) (u : Position r x L p q w k A B) :
    ((q:Rat)-p-w)*(A+B)<((p:Rat)+w)*(2*q-27) ∧
    ((q:Rat)-p-w)*A<(p:Rat)*(2*q-27) := by
  have h1 := exactSide s u h
  have h2 := exactSide (undo s) (reflect s u) (by omega)
  have l:=enough s.toWindow (by omega);unfold legal at l
  have q0:=Rat.intCast_le_intCast.mpr (show 1≤q by omega)
  have p0:=Rat.intCast_le_intCast.mpr (show 1≤p by have:=s.hp;omega)
  have e:=Rat.intCast_le_intCast.mpr (show 1≤q-w by omega)
  have : (0:Rat)<q := by grind
  have la:=Rat.mul_lt_mul_of_pos_left h1 (show 0<(q:Rat)-w by grind)
  have lb:=Rat.mul_lt_mul_of_pos_left h2 (show 0<(p:Rat) by grind)
  constructor
  · grind
  apply Rat.lt_of_mul_lt_mul_left _ (by grind : 0≤(q:Rat))
  grind

theorem seven (s : Jump r L x y z R p q w)
    (h : p+q+w<27) (u : Position r x L p q w k A B) (f : 6≤A) :
    hard p q w ∧ A<15/2 := by
  have hp:=s.hp;have hw:=s.hw
  have l:=enough s.toWindow (by omega);unfold legal at l
  have xx:=(ceiling s (by omega) u).2
  have z : (0:Rat)<q-(p:Rat)-w := by
    have := Rat.intCast_le_intCast.mpr (show 1≤q-p-w by omega)
    grind
  have t := Rat.mul_le_mul_of_nonneg_left f (Rat.le_of_lt z)
  have i : 6*(q-p-w)<p*(2*q-27) := Rat.intCast_lt_intCast.mp (by grind)
  have sel : hard p q w := by
    unfold hard
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨sel,?_⟩
  unfold hard at sel
  rcases sel with (⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|
                   ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl⟩) <;> grind

theorem sumBound (s : Jump r L x y z R p q w)
    (h : p+q+w≤27) (u : Position r x L p q w k A B) :
    A+B<13 ∧ (p+q+w<27 → 3*(A+B)<25) := by
  have xx:=(ceiling s h u).1
  have l:=enough s.toWindow (by omega);unfold legal at l
  have z : (0:Rat)<q-(p:Rat)-w := by
    have := Rat.intCast_le_intCast.mpr (show 1≤q-p-w by omega)
    grind
  have J : (p+w)*(2*q-27)≤13*(q-p-w) ∧
      (p+q+w<27 → 3*((p+w)*(2*q-27))≤25*(q-p-w)) := by
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  constructor
  · have := Rat.intCast_le_intCast.mpr J.1
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt z);grind
  intro e
  have := Rat.intCast_le_intCast.mpr (J.2 e)
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt z);grind

theorem starter (s : Jump r L x y z R p q w) (h : p+q+w≤27)
    (u : Position r x L p q w k A B) (ord : B≤A) (f : 3≤A) :
    2*(27-p-q-w)≤q-w := by
  have l:=enough s.toWindow (by omega);unfold legal at l
  have i:=exactSide s u h
  have hp:=s.hp;have hw:=s.hw
  by_cases j : 2*p≤q
  · have := Rat.mul_nonneg (show 0≤(q:Rat)-2*p by have:= Rat.intCast_le_intCast.mpr j;grind)
      (show 0≤A-3 by grind)
    have := Rat.mul_nonneg (show 0≤(p:Rat) by have:= Rat.intCast_le_intCast.mpr hp;grind)
      (show 0≤A-B by grind)
    have g : 3*(q-2*p)<p*(2*q-27) := Rat.intCast_lt_intCast.mp (by grind)
    by_cases e : 18≤q
    · omega
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 by omega) with rfl|rfl|rfl|rfl <;> omega
  omega
end E612.Shift
