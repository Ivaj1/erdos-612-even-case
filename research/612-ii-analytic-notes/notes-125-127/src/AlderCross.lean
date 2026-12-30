import AlderForward
namespace E612.Alder
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


theorem ceiling (a : 0<n) (p : 0≤J) :
    ∃h:Int,0≤h ∧ n*(h-1)≤J ∧ J≤n*h := by
  have t:=Int.mul_nonneg (show 0≤n-1 by omega) p
  obtain ⟨h,b,c,d⟩:=firstInt (fun i=>J≤n*i) p (by grind)
  refine ⟨h,b,?_,c⟩
  by_cases z : h=0
  · rw [z];grind
  by_cases q : J≤n*(h-1)
  · have :=d (h-1) (by omega) q;omega
  omega

theorem pivot (g : Gate r L x y z R p q w) (u : L≤x)
    (m : bill p q w<0) (nn : n=speed p q w) :
    0≤5*point n (width x L) L z 0 ∧
    50000*point n (width x L) L z 0=
      10000*n*axis r x L + change r x L R z*width x L := by
  have v:=(extentLoss g (by unfold bill at m;omega)).2.2
  have w0:=(extentLoss g.rev (by unfold bill at m;omega)).2.2
  have d:=shift g
  have a:=g.hl;have h:=g.hz;have t:=g.he
  have j:=rawLevels g;unfold rank at j
  have q0:=g.hw;have u0:=g.lo
  have e : 0<n ∧ 0≤z-L := by unfold bill speed at *;omega
  have :=Int.mul_nonneg e.2 (show 0≤width x L by unfold width;omega)
  have :=Int.mul_nonneg (show 0≤L by omega) (show 0≤n by omega)
  constructor
  · unfold point;grind
  unfold change axis
  rw [show max 0 (x-8*r)=0 by omega,show max 0 (R-8*r)=0 by omega]
  rw [←nn] at d
  have j0:=congrArg (fun k=>width x L*k) d
  unfold point;unfold width at *;grind

theorem fraction (hr : 250≤r) (g : Gate r L x y z R p q w) (u : L≤x)
    (v : R≤z) (m : bill p q w<0) :
    -45000*bill p q w*width x L≤speed p q w*Q r x L := by
  obtain ⟨_,hh,a⟩:=lossBound g (by unfold bill at m;omega) u
  obtain ⟨d0,h0⟩:=limits hr g.hl u
  obtain ⟨o,t⟩:=pivot g u m rfl
  obtain ⟨b,b0,b1,b2⟩:=ceiling a o
  let h:=min b (alt r x L)
  have c : h≤alt r x L := by unfold h;omega
  have n : 0≤h := by unfold h;omega
  have j:=Int.mul_le_mul_of_nonneg_left (show h-1≤b-1 by unfold h;omega)
    (show 0≤speed p q w by omega)
  obtain ⟨u0,u1⟩:=trip hr g a rfl (i:=0) (by omega) d0 (by unfold width;omega)
    (fun k l f=>diagonal hr a l f c (Int.le_trans j b1))
  rw [areaZero,Int.sub_zero,Int.sub_zero] at u0 u1
  rw [show bend r 0=0 by unfold bend;omega] at u1
  have e:=Int.mul_le_mul_of_nonneg_left (earned (r:=r) (width x L) n (by omega) c)
    (show 0≤speed p q w by omega)
  unfold Q
  by_cases f : alt r x L≤b
  · rw [show h=alt r x L by unfold h;omega] at u0 e;grind
  have k:=congrArg (fun i=>speed p q w*i) (exactAlt r x L)
  rw [show h=b by unfold h;omega] at u1 e
  grind

theorem cross (hr : 250≤r) (g : Gate r L x y z R p q w) (u : L≤x)
    (v : R≤z) :
    -Q r z R-Q r x L≤450000000*bill p q w := by
  by_cases m : 0≤bill p q w
  · unfold Q;have :=gain0 r (alt r z R) (width z R);have :=gain0 r (alt r x L) (width x L);omega
  have a:=(lossBound g (by unfold bill at m;omega) u).2.2
  have f:=fraction hr g u v (by omega)
  have e:=fraction hr g.rev v u (by unfold bill at *;omega)
  rw [show bill w q p=bill p q w by unfold bill;omega,show speed w q p=speed p q w by unfold speed;omega] at e
  have j:=congrArg (fun i=>bill p q w*i) (shift g)
  apply Int.le_of_mul_le_mul_left _ a
  unfold width at *;grind

end E612.Alder
