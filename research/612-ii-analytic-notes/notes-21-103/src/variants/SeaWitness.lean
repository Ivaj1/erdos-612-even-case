import SeaReduction
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


set_option maxRecDepth 10000
theorem make30 {a b c : Int} (t :
    1≤L ∧ 1≤x ∧ 1≤y ∧ 1≤z ∧ 1≤R ∧ 1≤p ∧ 1≤q ∧ 1≤w ∧
    x+y+z=27*30-9+q ∧ L+q=z+p ∧ R+q=x+w ∧
    q*x+p*y≤2*30*p*q ∧ q*z+w*y≤2*30*q*w ∧ sector 30 x L ∧ sector 30 R z ∧
    ((a-1)*p<x ∧ x≤a*p ∧ a≤2*30 ∧ x+max 0 (y-(2*30-a)*q)≤a*p) ∧
    HalfCore.Contact 30 x y z p q w b ∧
    ((c-1)*w<z ∧ z≤c*w ∧ c≤2*30 ∧ z+max 0 (y-(2*30-c)*q)≤c*w)) :
    Window 30 L x y z R p q w := by
  obtain ⟨i,j,k,l,m,n,o,s,tt,lt,rt,f,g,h,u,v,d,e⟩:=t
  exact ⟨⟨by decide,i,j,k,l,m,n,o,s,tt,lt,rt,f,g,h,u⟩,⟨a,v⟩,⟨b,d⟩,⟨c,e⟩⟩

theorem reached30 : Below 30 374 27 180 35 11 0 11 ∧
    Window 30 35 180 594 43 166 8 16 2 := by
  have t0 : Window 30 27 374 415 24 363 15 12 1 := by
    apply make30 (a:=25) (b:=35) (c:=24)
    unfold sector HalfCore.Contact;decide +kernel
  have t1 : Window 30 24 363 429 21 352 15 12 1 := by
    apply make30 (a:=25) (b:=36) (c:=21)
    unfold sector HalfCore.Contact;decide +kernel
  have t2 : Window 30 21 352 442 20 340 14 13 1 := by
    apply make30 (a:=26) (b:=34) (c:=20)
    unfold sector HalfCore.Contact;decide +kernel
  have t3 : Window 30 20 340 455 19 328 14 13 1 := by
    apply make30 (a:=25) (b:=35) (c:=19)
    unfold sector HalfCore.Contact;decide +kernel
  have t4 : Window 30 19 328 468 18 316 14 13 1 := by
    apply make30 (a:=24) (b:=36) (c:=18)
    unfold sector HalfCore.Contact;decide +kernel
  have t5 : Window 30 18 316 481 17 304 14 13 1 := by
    apply make30 (a:=23) (b:=37) (c:=17)
    unfold sector HalfCore.Contact;decide +kernel
  have t6 : Window 30 17 304 494 16 292 14 13 1 := by
    apply make30 (a:=22) (b:=38) (c:=16)
    unfold sector HalfCore.Contact;decide +kernel
  have t7 : Window 30 16 292 507 15 280 14 13 1 := by
    apply make30 (a:=21) (b:=39) (c:=15)
    unfold sector HalfCore.Contact;decide +kernel
  have t8 : Window 30 15 280 520 14 268 14 13 1 := by
    apply make30 (a:=20) (b:=40) (c:=14)
    unfold sector HalfCore.Contact;decide +kernel
  have t9 : Window 30 14 268 530 18 254 11 15 1 := by
    apply make30 (a:=25) (b:=36) (c:=18)
    unfold sector HalfCore.Contact;decide +kernel
  have t10 : Window 30 18 254 541 20 241 12 14 1 := by
    apply make30 (a:=22) (b:=39) (c:=20)
    unfold sector HalfCore.Contact;decide +kernel
  have t11 : Window 30 20 241 552 22 229 12 14 2 := by
    apply make30 (a:=21) (b:=40) (c:=11)
    unfold sector HalfCore.Contact;decide +kernel
  have t12 : Window 30 22 229 562 24 217 12 14 2 := by
    apply make30 (a:=20) (b:=41) (c:=12)
    unfold sector HalfCore.Contact;decide +kernel
  have t13 : Window 30 24 217 570 29 204 10 15 2 := by
    apply make30 (a:=22) (b:=38) (c:=15)
    unfold sector HalfCore.Contact;decide +kernel
  have t14 : Window 30 29 204 579 32 192 11 14 2 := by
    apply make30 (a:=19) (b:=42) (c:=16)
    unfold sector HalfCore.Contact;decide +kernel
  have t15 : Window 30 32 192 588 35 180 11 14 2 := by
    apply make30 (a:=18) (b:=42) (c:=18)
    unfold sector HalfCore.Contact;decide +kernel
  have t16 : Window 30 35 180 594 43 166 8 16 2 := by
    apply make30 (a:=23) (b:=38) (c:=22)
    unfold sector HalfCore.Contact;decide +kernel
  have g : Below 30 180 35 180 35 0 0 0 := .stop (by decide) (by decide)
  have g : Below 30 192 32 180 35 0 0 0 :=
    Below.move (h:=0) (M:=0) (N:=0) (by decide) (by decide) t15 g
  have g : Below 30 204 29 180 35 0 0 0 :=
    Below.move (h:=0) (M:=0) (N:=0) (by decide) (by decide) t14 g
  have g : Below 30 217 24 180 35 0 0 0 :=
    Below.move (h:=0) (M:=0) (N:=0) (by decide) (by decide) t13 g
  have g : Below 30 229 22 180 35 1 0 1 :=
    Below.move (h:=1) (M:=0) (N:=0) (by decide) (by decide) t12 g
  have g : Below 30 241 20 180 35 2 0 2 :=
    Below.move (h:=2) (M:=1) (N:=0) (by decide) (by decide) t11 g
  have g : Below 30 254 18 180 35 2 0 2 :=
    Below.move (h:=2) (M:=2) (N:=0) (by decide) (by decide) t10 g
  have g : Below 30 268 14 180 35 2 0 2 :=
    Below.move (h:=2) (M:=2) (N:=0) (by decide) (by decide) t9 g
  have g : Below 30 280 15 180 35 3 0 3 :=
    Below.move (h:=3) (M:=2) (N:=0) (by decide) (by decide) t8 g
  have g : Below 30 292 16 180 35 4 0 4 :=
    Below.move (h:=4) (M:=3) (N:=0) (by decide) (by decide) t7 g
  have g : Below 30 304 17 180 35 5 0 5 :=
    Below.move (h:=5) (M:=4) (N:=0) (by decide) (by decide) t6 g
  have g : Below 30 316 18 180 35 6 0 6 :=
    Below.move (h:=6) (M:=5) (N:=0) (by decide) (by decide) t5 g
  have g : Below 30 328 19 180 35 7 0 7 :=
    Below.move (h:=7) (M:=6) (N:=0) (by decide) (by decide) t4 g
  have g : Below 30 340 20 180 35 8 0 8 :=
    Below.move (h:=8) (M:=7) (N:=0) (by decide) (by decide) t3 g
  have g : Below 30 352 21 180 35 9 0 9 :=
    Below.move (h:=9) (M:=8) (N:=0) (by decide) (by decide) t2 g
  have g : Below 30 363 24 180 35 10 0 10 :=
    Below.move (h:=10) (M:=9) (N:=0) (by decide) (by decide) t1 g
  have g : Below 30 374 27 180 35 11 0 11 :=
    Below.move (h:=11) (M:=10) (N:=0) (by decide) (by decide) t0 g
  exact ⟨g,t16⟩

theorem tag30 : Reef.tag 30 374 27=7 := by
  unfold Reef.tag Reef.twice Reef.need Beam.reserve Beam.room Bridge.stock Beam.pledge Beam.reach Beam.bonus Beam.tunnel
  decide +kernel
end E612.Sea
