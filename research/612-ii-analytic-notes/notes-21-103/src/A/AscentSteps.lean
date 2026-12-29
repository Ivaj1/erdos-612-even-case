import AscentOpen
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

theorem priceSmall (v : Pair r y p q w) (a : 120*r+8<13*y) (l : q≤13) :
    63≤2*(p+w)+3*q := by
  have hp:=v.hp;have hq:=v.hq;have hw:=v.hw;have k:=v.hr
  by_cases g : 63≤2*(p+w)+3*q
  · exact g
  have c:=v.gap;have e:=v.sum
  by_cases t : q=13
  · subst q
    have :=Int.mul_nonneg (show 0≤13-p-w by omega) (Int.le_of_lt c);grind
  have :=Int.mul_nonneg (show 0≤62-3*q-2*(p+w) by omega) (Int.le_of_lt c)
  have :=Int.mul_nonneg (show 0≤62-5*q by omega) (show 0≤13*y-120*r-8 by omega)
  have :=bowl (-10) 50 78 (by decide) (by decide) (by decide) (-q)
  have h : 0≤78*q*q-1510*q+7440 := by grind
  have :=Int.mul_nonneg (show 0≤r-16 by omega) h
  have :=bowl (-10) 1046 1274 (by decide) (by decide) (by decide) (-q)
  grind

theorem way (v : Pair r y p q w) (l : 14≤q) (a : 2*y≤51*r) :
    36≤p+w+2*q := by
  have hp:=v.hp;have hw:=v.hw;have k:=v.hr
  by_cases g : 36≤p+w+2*q
  · exact g
  have c:=v.gap;have e:=v.sum
  have :=Int.mul_nonneg (show 0≤35-2*q-(p+w) by omega) (Int.le_of_lt c)
  have :=Int.mul_nonneg (show 0≤3*q-35 by omega) (show 0≤51*r-2*y by omega)
  have :=bowl (-15) 1 8 (by decide) (by decide) (by decide) (-q)
  have h : 0≤8*q*q-239*q+1785 := by grind
  have :=Int.mul_nonneg (show 0≤r by omega) h
  have :=Int.mul_pos (show 0<q by omega) (show 0<q-9 by omega)
  grind

theorem far (v : Pair r y p q w) (l : 14≤q) (a : y≤23*r) :
    63≤2*(p+w)+3*q := by
  have hp:=v.hp;have hw:=v.hw;have k:=v.hr
  by_cases g : 63≤2*(p+w)+3*q
  · exact g
  have c:=v.gap;have e:=v.sum
  have :=Int.mul_nonneg (show 0≤62-3*q-2*(p+w) by omega) (Int.le_of_lt c)
  have :=Int.mul_nonneg (show 0≤5*q-62 by omega) (show 0≤23*r-y by omega)
  have :=bowl 15 5 6 (by decide) (by decide) (by decide) q
  have h : 0≤6*q*q-185*q+1426 := by grind
  have :=Int.mul_nonneg (show 0≤r by omega) h
  have :=Int.mul_pos (show 0<q by omega) (show 0<q-9 by omega)
  grind
end E612.Ascent
