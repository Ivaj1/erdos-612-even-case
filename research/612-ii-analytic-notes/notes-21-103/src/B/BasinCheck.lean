import BasinWitness
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem nextCut : test 80 451 120 (effective 14 5 17 (-1)) := by
  unfold test;decide +kernel

theorem nextShare (t : Below 80 A B 451 120 h N h) (e : sector 80 A B) (b : 1≤B) :
    Bank.share 5 17 (-1) (2*(h-14)-Reef.tag 80 A B) :=
  enoughShare (by decide) b e t nextCut

theorem price436 : pool 80 436 130=40040*2370 ∧ pivot 80 436 130 13=1660 ∧
    ¬ test 80 436 130 (effective 13 5 17 (-1)) := by
  unfold test;decide +kernel

set_option maxRecDepth 8000
theorem suffix80 : Descent 80 436 130 262 257 13 13 15 ∧
    Window 80 257 262 1637 268 251 5 16 5 := by
  have t2 : Window 80 130 436 1595 134 425 10 14 3 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t3 : Window 80 134 425 1601 140 413 9 15 3 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t4 : Window 80 140 413 1606 147 401 8 15 3 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t5 : Window 80 147 401 1611 154 389 8 15 3 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t6 : Window 80 154 389 1615 163 376 7 16 3 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t7 : Window 80 163 376 1619 172 363 7 16 3 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t8 : Window 80 172 363 1622 183 349 6 17 3 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t9 : Window 80 183 349 1626 191 338 7 15 4 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t10 : Window 80 191 338 1629 199 327 7 15 4 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t11 : Window 80 199 327 1631 209 315 6 16 4 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t12 : Window 80 209 315 1633 219 303 6 16 4 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t13 : Window 80 219 303 1635 228 293 6 15 5 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t14 : Window 80 228 293 1636 237 283 6 15 5 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t15 : Window 80 237 283 1637 246 273 6 15 5 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t16 : Window 80 246 273 1637 257 262 5 16 5 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t17 : Window 80 257 262 1637 268 251 5 16 5 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  refine ⟨?_,t17⟩
  have v := Descent.stop (r:=80) (by decide : (257:Int)≤262)
  have v := Descent.move (single80 (k:=1) t16 (by decide)) v
  have v := Descent.move (single80 (k:=1) t15 (by decide)) v
  have v := Descent.move (single80 (k:=1) t14 (by decide)) v
  have v := Descent.move (single80 (k:=1) t13 (by decide)) v
  have v := Descent.move (single80 (k:=1) t12 (by decide)) v
  have v := Descent.move (single80 (k:=1) t11 (by decide)) v
  have v := Descent.move (single80 (k:=1) t10 (by decide)) v
  have v := Descent.move (single80 (k:=1) t9 (by decide)) v
  have v := Descent.move (single80 (k:=1) t8 (by decide)) v
  have v := Descent.move (single80 (k:=1) t7 (by decide)) v
  have v := Descent.move (single80 (k:=1) t6 (by decide)) v
  have v := Descent.move (single80 (k:=1) t5 (by decide)) v
  have v := Descent.move (single80 (k:=1) t4 (by decide)) v
  have v := Descent.move (single80 (k:=0) t3 (by decide)) v
  have v := Descent.move (single80 (k:=0) t2 (by decide)) v
  exact v

theorem limitAtPeak :
    Descent 80 436 130 262 257 13 13 15 ∧
    Window 80 257 262 1637 268 251 5 16 5 ∧
    ¬test 80 436 130 (effective 13 5 17 (-1)) :=
  ⟨suffix80.1,suffix80.2,price436.2.2⟩
end E612.Basin
