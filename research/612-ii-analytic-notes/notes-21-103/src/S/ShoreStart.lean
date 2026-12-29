import ShoreDown
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

open Reef

theorem deep (hr : 16≤r) (hb : 1≤B) (h : A+B≤9*r) (g : A-B≤52) :
    tag r A B≤ -22 := by
  have c := cash (D:=A) hr hb
  have d := form hr A B
  have p := positive hr
  have e : need r A B ≤ ((-11:Int):Rat) := by
    apply Rat.le_of_mul_le_mul_left _ p
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr
      (show 740≤7*(27*r-38-2*A-2*B) by omega)) (Rat.le_of_lt p)
    have := Rat.intCast_le_intCast.mpr hr
    have := Rat.intCast_le_intCast.mpr g
    grind
  have := subround (show need r A B+need r A B≤((-22:Int):Rat) by grind)
  unfold tag;omega

theorem calm (hr : 16≤r) (hb : 1≤B) (h : toll r A B=0) (g : A-B≤52) :
    tag r A B≤0 := by
  have c := cash (D:=A) hr hb
  have d := form hr A B
  have p := positive hr
  have e : need r A B ≤ ((0:Int):Rat) := by
    apply Rat.le_of_mul_le_mul_left _ p
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr
      (show 100≤7*(27*r-38-2*A-2*B) by unfold toll goal cut at h;omega)) (Rat.le_of_lt p)
    have := Rat.intCast_le_intCast.mpr hr
    have := Rat.intCast_le_intCast.mpr g
    grind
  have := subround (show need r A B+need r A B≤((0:Int):Rat) by grind)
  unfold tag;omega

theorem largeCenter (s : Window r L x y z R p q w) (u : 25≤q) (c : p+q+w≤29) :
    x+L≤9*r := by
  have hr:=s.hr;have hp:=s.hp;have hw:=s.hw;have l:=s.left
  have :=s.first;have :=s.last;have :=s.triple;have :=s.hy
  have eq : q=25 ∨ q=26 ∨ q=27 := by omega
  have sum : q*(x+z)≤8*r*q := by
    have := Int.mul_nonneg (show 0≤4-p-w by omega) (show 0≤2*r*q by
      exact Int.mul_nonneg (by omega) (by omega))
    have := Int.mul_nonneg (show 0≤p+w by omega) (show 0≤y by omega)
    grind
  rcases eq with rfl|rfl|rfl <;> omega

theorem start (hr : 16≤r) (f : sector r A B) : ¬ fails r A B A B 0 := by
  rintro ⟨y,z,R,p,q,w,s,h,c,v⟩
  have b:=s.hL;have hp:=s.hp;have hw:=s.hw;have :=s.right;have :=s.left
  have t:=tagBound hr f
  have n:=Bank.peak s
  unfold Bank.share at v
  by_cases z1 : p+q+w≤26
  · have d := (size s.toStep z1).1
    unfold T at d
    have := deep hr b (by omega : A+B≤9*r) (by omega)
    omega
  by_cases z2 : p+q+w=27
  · have := calm hr b (free s.toStep (by omega)) (by omega)
    omega
  have b0:=form hr A B
  have m:=(Beam.money hr A B).2.2
  have a:=Rat.intCast_le_intCast.mpr hr
  by_cases z3 : p+q+w≤29
  · by_cases k : 25≤q
    · have := deep hr b (largeCenter s k z3) (by omega);omega
    have g :=Rat.intCast_le_intCast.mpr (show A-B≤46 by omega)
    have e : need r A B<((1:Int):Rat) := by
      apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (positive hr));grind
    have := above e;unfold tag at v;omega
  have g:= Rat.intCast_le_intCast.mpr (show A-B≤60 by omega)
  have e : need r A B<((2:Int):Rat) := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (positive hr));grind
  have := above e;unfold tag at v;omega
end E612.Shore
