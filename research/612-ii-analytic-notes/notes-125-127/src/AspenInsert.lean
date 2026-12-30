import AspenViews
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}

def point (n D L z j : Int) := 10000*L*n+(z-L)*(D-j)
def strip (r h j n Y : Int) :=
  3000*n*(h-1)≤3000*(n*j+5*Y)+n*bend r j

theorem view (hr : 200≤r) (g : Gate r L x y z R p q w)
    (a : 0<n) (nn : n=speed p q w)
    (g0 : bill p q w≤2) (k0 : 0≤j) (k1 : j<56000*r)
    (d0 : j≤width x L) (d1 : width R z≤j)
    (yc : Y=point n (width x L) L z j) (f : strip r h j n Y) :
    View r h j n Y p q w := by
  have t:=g.lo;have b:=g.hi
  have l:=g.hl;have c:=g.hz;have d:=g.start;have e:=g.edge
  have v:=rawLevels g
  unfold rank at v;unfold bill at g0
  have z0 : width x L-width R z=10000*n := by unfold speed width at *;omega
  have o : width x L-j≤10000*n := by omega
  have b0 : 0≤width x L-j := by omega
  refine ⟨a,k0,k1,g.hp,g.hw,by omega,by omega,by omega,by omega,by omega,?_,?_,?_,?_,f⟩
  · have k:=interpolation (A:=0) (B:=-1) (J:=0) a b0 o
      (show 0*width x L+ -1*(10000*L)≤0 by omega)
      (show 0*width R z+ -1*(10000*z)≤0 by omega) rfl z0 yc
    omega
  · have k:=interpolation (A:=1) (B:=2) (J:=120000*r) a b0 o
      (show 1*width x L+2*(10000*L)≤120000*r by unfold width;omega)
      (show 1*width R z+2*(10000*z)≤120000*r by unfold width;omega) rfl z0 yc
    omega
  · exact interpolation a b0 o (outside hr g).1 (outside hr g).2 rfl z0 yc
  · obtain ⟨k1,k2⟩:=outside hr g.rev
    have u : -w*width x L+(q-2*w)*(10000*L)≤budget w q p*r := by unfold width at *;grind
    have v : -w*width R z+(q-2*w)*(10000*z)≤budget w q p*r := by unfold width at *;grind
    exact interpolation a b0 o u v rfl z0 yc

theorem lines (r x L : Int) (k l : Int) (e : (k=13 ∧ l=0) ∨ (k=10 ∧ l=420) ∨ (k=6 ∧ l=1540)) :
    10*alt r x L≤(10+k)*width x L+500000*L+100*l*r := by
  have t:=exactAlt r x L
  unfold axis bend width at *
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem band (hr : 200≤r) (j : Int) :
    ∃ k l, ((k=13 ∧ l=0) ∨ (k=10 ∧ l=420) ∨ (k=6 ∧ l=1540)) ∧
      bend r j=300*(k*j+100*l*r) := by
  refine ⟨tilt r j,rise r j,?_,(kink hr j).2.1⟩
  unfold tilt rise;split <;> first | omega | split <;>omega

theorem middle (hr : 200≤r) (a : 0<n)
    (d : width x L-width R z=10000*n)
    (d0 : j≤width x L) (d1 : width R z≤j)
    (c : h≤alt r x L) (f : h≤alt r R z) :
    strip r h j n (point n (width x L) L z j) := by
  obtain ⟨k,l,ek,t⟩:=band hr j
  have p0:=Int.mul_le_mul_of_nonneg_right (Int.le_trans (show 10*h≤10*alt r x L by omega)
    (lines r x L k l ek)) (show 0≤10000*n-(width x L-j) by omega)
  have p1:=Int.mul_le_mul_of_nonneg_right (Int.le_trans (show 10*h≤10*alt r R z by omega)
    (lines r R z k l ek)) (show 0≤width x L-j by omega)
  rw [show width R z=width x L-10000*n by omega] at p1
  unfold strip point;rw [t];grind

theorem diagonal (hr : 200≤r) (a : 0<n)
    (hD : 0≤j) (d0 : j≤width x L)
    (c : h≤alt r x L) (f : n*(h-1)≤5*point n (width x L) L z 0) :
    strip r h j n (point n (width x L) L z j) := by
  obtain ⟨k,l,ek,t⟩:=band hr j
  by_cases q : width x L=0
  · have e : j=0 := by omega
    rw [e];unfold strip;rw [show bend r 0=0 by unfold bend;omega];grind
  have p0:=Int.mul_le_mul_of_nonneg_right (Int.le_trans (show 10*(h-1)≤10*alt r x L by omega)
    (lines r x L k l ek)) (Int.mul_nonneg hD (show 0≤n by omega))
  have p1:=Int.mul_le_mul_of_nonneg_right f (show 0≤width x L-j by omega)
  have t0:=Int.mul_nonneg (Int.mul_nonneg (show 0≤l by rcases ek with ⟨_,a⟩|⟨_,a⟩|⟨_,a⟩ <;>omega)
    (show 0≤r by omega)) (Int.mul_nonneg (show 0≤n by omega) (show 0≤width x L-j by omega))
  apply Int.le_of_mul_le_mul_left _ (show 0<width x L by omega)
  unfold point;unfold point at p1;rw [t];grind
end E612.Aspen
