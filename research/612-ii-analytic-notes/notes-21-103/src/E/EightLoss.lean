import EightBalance
namespace E612.Eight
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

theorem redBox (s : Step r L x y z R p q w) (v : Position r x L p q w k A B)
    (ord : B≤A) (h : p+q+w≤23) :
    A+B≤36/5 ∧ A≤32/5 ∧ 3*A≤16+4*B ∧
    ((q:Rat)-p)*A≤(p:Rat)*(2*q-24+B) ∧ ((q:Rat)-p-w)*B≤(w:Rat)*(2*q-24) := by
  have z := (short s).l13 (by omega)
  obtain ⟨a,b,u⟩ := space s v
  obtain ⟨x1,x2⟩ := inLoss s v (by omega)
  have z0 := Rat.intCast_le_intCast.mpr z
  have t := Rat.intCast_le_intCast.mpr h
  have p1 := Rat.intCast_le_intCast.mpr s.hp
  have w1 := Rat.intCast_le_intCast.mpr s.hw
  have e0 : 0≤A+B+2*q-24 := by grind
  have f := nn (show 0≤23-(q:Rat)-p-w by grind) e0
  have j : (2*(q:Rat)-23)*(A+B)≤(23-(q:Rat))*(2*q-24) := by grind
  have n : 0<2*(q:Rat)-23 := by grind
  have m1 : 0≤((q:Rat)-14)*(5*q-69) ∧ 0≤((q:Rat)-14)*(5*q-68) := by
    rcases (show q=13 ∨ 14≤q by omega) with a|b
    · subst q;grind
    have := Rat.intCast_le_intCast.mpr b
    exact ⟨nn (by grind) (by grind),nn (by grind) (by grind)⟩
  have g : A+B≤36/5 := by apply Rat.le_of_mul_le_mul_left _ n;grind
  have aa : ((q:Rat)-p)*A≤(p:Rat)*(2*q-24+B) := by grind
  have bb : ((q:Rat)-p-w)*B≤(w:Rat)*(2*q-24) := by
    apply Rat.le_of_mul_le_mul_left _ (show 0<(q:Rat) by grind)
    have := Rat.mul_le_mul_of_nonneg_left x1 (show 0≤(w:Rat) by grind)
    have := Rat.mul_le_mul_of_nonneg_left x2 (show 0≤(q:Rat)-p by grind)
    grind
  have hi : A≤32/5 := by
    have := Rat.mul_le_mul_of_nonneg_left g (show 0≤22-(q:Rat) by grind)
    have j0 := Rat.mul_le_mul_of_nonneg_left j (show 0≤22-(q:Rat) by grind)
    have j1 := Rat.mul_le_mul_of_nonneg_left x1 (Rat.le_of_lt n)
    have j2 := nn (show 0≤22-(q:Rat)-p by grind) e0
    have j3 := nn (Rat.le_of_lt n) j2
    apply Rat.le_of_mul_le_mul_left _ n
    apply Rat.le_of_mul_le_mul_left _ (show 0<(q:Rat) by grind)
    have := nn (show 0≤(q:Rat) by grind) m1.2
    grind
  refine ⟨g,hi,?_,aa,bb⟩
  have z' := nn (show 0≤22-(q:Rat)-p by grind) e0
  rcases (show q=13 ∨ q=14 ∨ 15≤q by omega) with rfl|rfl|q15
  · by_cases pw : p=9
    · have e : w=1 := by have := s.hw;omega
      subst p w;grind
    have := Rat.intCast_le_intCast.mpr (show p≤8 by have := s.hw;omega)
    have := nn (show 0≤8-(p:Rat) by grind) e0;grind
  · grind
  have := Rat.intCast_le_intCast.mpr q15
  have := nn (show 0≤(q:Rat)-14 by grind) (show 0≤6*(q:Rat)-88+11*B by grind)
  apply Rat.le_of_mul_le_mul_left _ (show 0<2*(q:Rat)-22 by grind)
  grind

theorem shield (s : Step r L x y z R p q w) (v : Position r x L p q w k A B)
    (ord : B≤A) (h : p+q+w≤23) (cut : j≤top B) :
    j-3*A/100+1/125≤guard A B := by
  obtain ⟨bound,wide,skew,_⟩ := redBox s v ord h
  have := best (space s v).2.1 ord bound wide skew
  grind
end E612.Eight
