import JuniperRuns
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
theorem zeroNine (s : 22≤r) : ¬Accounts r 9 0 := by
  rintro ⟨W,N,T⟩
  have H : Range r 9:=⟨by omega,by decide⟩
  obtain ⟨x,a,n0,p0,l0,u0⟩:=descend (27*r-10) (26*r-13) 13 (by omega) (by decide)
  obtain ⟨y,b,n1,p1,l1,u1⟩:=descend (x) (24*r-12) 12 (by omega) (by decide)
  obtain ⟨z,c,n2,p2,l2,u2⟩:=descend (y) (22*r-11) 11 (by omega) (by decide)
  obtain ⟨w,d,n3,p3,l3,u3⟩:=descend (z) (20*r-10) 10 (by omega) (by decide)
  obtain ⟨u,e,n4,p4,l4,u4⟩:=descend (w) (17*r-1) 9 (by omega) (by decide)
  obtain ⟨v,f,n5,p5,l5,u5⟩:=descend (u) (16*r) 10 (by omega) (by decide)
  obtain ⟨k,g,n6,p6,l6,u6⟩:=descend (v) (15*r+1) 11 (by omega) (by decide)
  obtain ⟨l,i,n7,p7,l7,u7⟩:=descend (k) (14*r+2) 12 (by omega) (by decide)
  obtain ⟨m,j,n8,p8,l8,u8⟩:=descend (l) (13) 13 (by omega) (by decide)
  have bound:=boundCount s p0 (by omega) p1 (by omega) p2 (by omega) p3 (by omega) p4 u4 p5 u5 p6 u6 p7 u7 p8 u8
  have w0:=series H T (q:=14) n0 p0 (by unfold rule;omega)
  have w1:=series H T (q:=13) n1 p1 (by unfold rule;omega)
  have w2:=series H T (q:=12) n2 p2 (by unfold rule;omega)
  have w3:=series H T (q:=11) n3 p3 (by unfold rule;omega)
  have w4:=series H T (q:=10) n4 p4 (by unfold rule;omega)
  have w5:=series H T (q:=11) n5 p5 (by unfold rule;omega)
  have w6:=series H T (q:=12) n6 p6 (by unfold rule;omega)
  have w7:=series H T (q:=13) n7 p7 (by unfold rule;omega)
  have w8:=series H T (q:=14) (x:=l) (z:=m+13) (n:=j-1) (by omega) (by omega) (by unfold rule;omega)
  have e1:=Int.mul_le_mul_of_nonneg_left (show 14≤m+13 by omega) (show 0≤2*r-1 by omega)
  have e2:=Int.mul_le_mul_of_nonneg_left (show 14≤m+13 by omega) (show 0≤2*r by omega)
  have w9:=unit H T (q:=m+13) (x:=m+13) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [show m+13-(m+13-1)=1 by omega] at w9
  have f0:=closing H T
  rw [show 9*(3*r-1)-1=27*r-10 by omega] at f0
  omega

theorem zero16 : ¬Accounts 16 9 0 := by
  rintro ⟨W,N,T⟩
  have H : Range 16 9:=⟨by decide,by decide⟩
  have w0:=series H T (q:=14) (x:=422) (z:=396) (n:=2) (by decide) (by decide) (by unfold rule;omega)
  have w1:=series H T (q:=13) (x:=396) (z:=372) (n:=2) (by decide) (by decide) (by unfold rule;omega)
  have w2:=series H T (q:=12) (x:=372) (z:=339) (n:=3) (by decide) (by decide) (by unfold rule;omega)
  have w3:=series H T (q:=11) (x:=339) (z:=309) (n:=3) (by decide) (by decide) (by unfold rule;omega)
  have w4:=series H T (q:=10) (x:=309) (z:=264) (n:=5) (by decide) (by decide) (by unfold rule;omega)
  have w5:=series H T (q:=11) (x:=264) (z:=254) (n:=1) (by decide) (by decide) (by unfold rule;omega)
  have w6:=series H T (q:=12) (x:=254) (z:=232) (n:=2) (by decide) (by decide) (by unfold rule;omega)
  have w7:=series H T (q:=13) (x:=232) (z:=220) (n:=1) (by decide) (by decide) (by unfold rule;omega)
  have w8:=series H T (q:=14) (x:=220) (z:=25) (n:=15) (by decide) (by decide) (by unfold rule;omega)
  have w9:=series H T (q:=25) (x:=25) (z:=1) (n:=1) (by decide) (by decide) (by unfold rule;omega)
  have f:=closing H T
  rw [show 9*(3*(16:Int)-1)-1=422 by decide] at f
  omega

theorem zero12 : ¬Accounts 12 10 0 := by
  rintro ⟨W,N,T⟩
  have H : Range 12 10:=⟨by decide,by decide⟩
  have w0:=series H T (q:=16) (x:=349) (z:=334) (n:=1) (by decide) (by decide) (by unfold rule;omega)
  have w1:=series H T (q:=15) (x:=334) (z:=320) (n:=1) (by decide) (by decide) (by unfold rule;omega)
  have w2:=series H T (q:=14) (x:=320) (z:=294) (n:=2) (by decide) (by decide) (by unfold rule;omega)
  have w3:=series H T (q:=13) (x:=294) (z:=270) (n:=2) (by decide) (by decide) (by unfold rule;omega)
  have w4:=series H T (q:=12) (x:=270) (z:=248) (n:=2) (by decide) (by decide) (by unfold rule;omega)
  have w5:=series H T (q:=11) (x:=248) (z:=218) (n:=3) (by decide) (by decide) (by unfold rule;omega)
  have w6:=series H T (q:=12) (x:=218) (z:=207) (n:=1) (by decide) (by decide) (by unfold rule;omega)
  have w7:=series H T (q:=13) (x:=207) (z:=195) (n:=1) (by decide) (by decide) (by unfold rule;omega)
  have w8:=series H T (q:=15) (x:=195) (z:=181) (n:=1) (by decide) (by decide) (by unfold rule;omega)
  have w9:=series H T (q:=16) (x:=181) (z:=1) (n:=12) (by decide) (by decide) (by unfold rule;omega)
  have f:=closing H T
  rw [show 10*(3*(12:Int)-1)-1=349 by decide] at f
  omega

end E612.Juniper
