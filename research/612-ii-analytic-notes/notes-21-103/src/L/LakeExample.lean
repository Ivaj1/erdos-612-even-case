import LakeStrict
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

theorem move80 (f : 14≤q ∧ 1≤x ∧ 1≤z ∧ 1≤L ∧ 1≤R ∧
    sector 80 x L ∧ sector 80 R z ∧ x+y+z=27*80-9+q ∧ L+q=z+p ∧ R+q=x+w ∧
    Shore.fit 80 q x z p ∧ Shore.fit 80 q z x w) : Window 80 L x y z R p q w := by
  obtain ⟨a,b,c,d,e,g,h,i,j,k,l⟩:=f
  exact (Shore.rule (by decide : (16:Int)≤80) a b c d e g h i j k).mpr l

theorem single80 (s : Window 80 L x y z R p q w)
    (f : L≤x ∧ z≤R ∧ p+q+w+k=27 ∧ 0≤k) : Stage 80 x L R z p q w k k :=
  ⟨f.1,⟨y,z,R,s,0,0,.stop f.2.1 (by decide),by omega⟩,by omega⟩

set_option maxRecDepth 8000
theorem example80 : Descent 80 465 112 262 257 15 15 17 ∧
    Window 80 257 262 1637 268 251 5 16 5 := by
  have t0 : Window 80 112 465 1582 120 451 8 16 2 := by
    apply move80;unfold sector Shore.fit;decide +kernel
  have t1 : Window 80 120 451 1587 130 436 7 17 2 := by
    apply move80;unfold sector Shore.fit;decide +kernel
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
  have v := Descent.move (single80 (k:=1) t1 (by decide)) v
  have v := Descent.move (single80 (k:=1) t0 (by decide)) v
  exact v

theorem falseFront : Front 80 995 100 465 112 10 ∧
    (∀ N, ¬Below 80 995 100 465 112 10 N 10) := by
  constructor
  · constructor <;> first | (unfold sector;decide +kernel) | decide +kernel
  intro N v
  have := must (by decide) (by decide) v (by decide +kernel)
  omega

theorem obstruction : Case 80 995 100 465 112 262 257 10 15 1637 268 251 5 16 5 := by
  exact ⟨falseFront.1,back example80.1,example80.2,by decide,by unfold Bank.share;decide +kernel,
    by decide,by decide +kernel⟩
end E612.Lake
