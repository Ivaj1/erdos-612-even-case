import AscentLaw
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

theorem bowl (k a b : Int) (g : 0≤b) (l : 0≤a) (s : a≤b) (q : Int) :
    0≤(q-k)*(b*(q-k)-a) := by
  by_cases d : q≤k
  · have :=Int.mul_nonneg g (show 0≤k-q by omega)
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by grind)
  have :=Int.mul_nonneg g (show 0≤q-k-1 by omega)
  exact Int.mul_nonneg (by omega) (by grind)

theorem grade6 (v : Pair r y p q w) (a : 6*r+2≤y) :
    40≤1*(p+w)+3*q := by
  have hp:=v.hp;have hq:=v.hq;have hw:=v.hw;have k:=v.hr
  by_cases g : 40≤1*(p+w)+3*q
  · exact g
  obtain ⟨u,t⟩:=limit v (by omega) a
  have :=Int.mul_nonneg (show 0≤39-3*q-1*(p+w) by omega) (Int.le_of_lt u)
  have d0 :=bowl 6 3 6 (by decide) (by decide) (by decide) q
  have d1 :=bowl 6 53 97 (by decide) (by decide) (by decide) q
  have d : 0≤6*q*q-75*q+234 := by grind
  have e : 0<16*(6*q*q-75*q+234)+q*q-17*q+78 := by grind
  have :=Int.mul_nonneg (show 0≤r-16 by omega) d
  grind

theorem grade10 (v : Pair r y p q w) (a : 10*r≤y) :
    118≤2*(p+w)+9*q := by
  have hp:=v.hp;have hq:=v.hq;have hw:=v.hw;have k:=v.hr
  by_cases g : 118≤2*(p+w)+9*q
  · exact g
  obtain ⟨u,t⟩:=limit v (by omega) a
  have :=Int.mul_nonneg (show 0≤117-9*q-2*(p+w) by omega) (Int.le_of_lt u)
  have d0 :=bowl 8 2 18 (by decide) (by decide) (by decide) q
  have d1 :=bowl 8 18 290 (by decide) (by decide) (by decide) q
  have d : 0≤18*q*q-290*q+1170 := by grind
  have e : 0<16*(18*q*q-290*q+1170)+2*q*(q-9) := by grind
  have :=Int.mul_nonneg (show 0≤r-16 by omega) d
  grind

theorem grade13 (v : Pair r y p q w) (a : 13*r≤y) :
    78≤1*(p+w)+6*q := by
  have hp:=v.hp;have hq:=v.hq;have hw:=v.hw;have k:=v.hr
  by_cases g : 78≤1*(p+w)+6*q
  · exact g
  obtain ⟨u,t⟩:=limit v (by omega) a
  have :=Int.mul_nonneg (show 0≤77-6*q-1*(p+w) by omega) (Int.le_of_lt u)
  have d0 :=bowl 9 2 12 (by decide) (by decide) (by decide) q
  have d1 :=bowl 9 23 193 (by decide) (by decide) (by decide) q
  have d : 0≤12*q*q-218*q+1001 := by grind
  have e : 0<16*(12*q*q-218*q+1001)+q*(q-9) := by grind
  have :=Int.mul_nonneg (show 0≤r-16 by omega) d
  grind

theorem grade16 (v : Pair r y p q w) (a : 16*r≤y) :
    116≤1*(p+w)+9*q := by
  have hp:=v.hp;have hq:=v.hq;have hw:=v.hw;have k:=v.hr
  by_cases g : 116≤1*(p+w)+9*q
  · exact g
  obtain ⟨u,t⟩:=limit v (by omega) a
  have :=Int.mul_nonneg (show 0≤115-9*q-1*(p+w) by omega) (Int.le_of_lt u)
  have d0 :=bowl 10 3 18 (by decide) (by decide) (by decide) q
  have d1 :=bowl 10 37 289 (by decide) (by decide) (by decide) q
  have d : 0≤18*q*q-363*q+1840 := by grind
  have e : 0<16*(18*q*q-363*q+1840)+q*(q-9) := by grind
  have :=Int.mul_nonneg (show 0≤r-16 by omega) d
  grind

end E612.Ascent
