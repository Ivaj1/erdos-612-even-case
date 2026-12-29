import ShoreOrder
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

theorem slope (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : 14≤t (k+1))
    (u : b (k+1)<a (k+1)) :
    a (k+1)+b (k+1)≤a k+b k := by
  have c:=s.go k (by omega)
  have q:=enough c.hr l
  have e:=(mono s d i l h u).1
  let V := max (b (k+1)) (a k+b k-b (k+1))
  have f:= tightA s d i l h (by unfold V;omega : b (k+1)≤V)
    (better q c.hx c.hz (by omega) c.hz c.hx (by unfold V;omega) (by unfold V;omega) (own c))
  unfold V at f;omega

theorem grow (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : 15≤t (k+1))
    (u : 1<b (k+1)) :
    b (k+1)<b (k+2) := by
  have g :=s.go (k+1) i
  have r0:=g.hr
  have z0 : 1≤b (k+2) :=g.hz
  have hx:=g.hx
  have st:=g.start
  unfold sector at st
  have v : 2*r≤H r (t (k+1)) := by
    have :=Int.mul_nonneg (show 0≤t (k+1)-15 by omega) (show 0≤2*r-1 by omega)
    unfold H;grind
  have w : fit r (t (k+1)) (a (k+1)) (b (k+2)) (t (k+1)-1) := by
    refine ⟨by omega,?_⟩
    rw [show t (k+1)-(t (k+1)-1)=1 by omega, Int.one_mul]
    have j :=Int.mul_le_mul_of_nonneg_left (show 14≤t (k+1)-1 by omega)
      (show 0≤H r (t (k+1))+b (k+2) by omega)
    apply top hx (by omega);omega
  have : b (k+1)≤max 1 (b (k+2)-1) :=
    tightB s d i l (by omega) (by omega) (better (enough r0 (by omega)) hx hx
      (by omega) z0 z0 (by omega) (by omega) w)
  omega

theorem zero (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : t (k+1)=14)
    (u : 1<b (k+1)) (e : b (k+1)=b (k+2)) :
    13*(r-5+b (k+2))<a (k+1) := by
  have g :=s.go (k+1) i
  by_cases c : a (k+1)≤13*(r-5+b (k+2))
  · have j:=top g.hx (by decide : (1:Int)≤13)
      (show a (k+1)≤(r-5+b (k+2))*13 by omega)
    have f : fit r (t (k+1)) (a (k+1)) (b (k+2)) (b (k+1)-1+t (k+1)-b (k+2)) := by
      rw [show b (k+1)-1+t (k+1)-b (k+2)=13 by omega,h]
      unfold fit H;omega
    have := tightB s d i l (by omega) (by omega : 1≤b (k+1)-1) f
    omega
  omega

theorem convex (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : t k=t (k+1))
    (u : b (k+1)<a (k+1)) :
    a k+a (k+2)≥2*a (k+1) ∧ b k+b (k+2)≥2*b (k+1) ∧
    a k+b k+a (k+2)+b (k+2)≥2*(a (k+1)+b (k+1)) := by
  have := curve s d i l (by omega) u;omega
end E612.Shore
