import ShoreTight
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

theorem expand (hr : 16≤r) (hq : 14≤q) (hq' : q≤j)
    (hx : 1≤x) (hz : 1≤z) (ha : 1≤A) (u : A≤x) (v : z≤B)
    (b : 0≤i) (h : fit r q x z (q-i)) : fit r j A B (j-i) := by
  have g : H r q≤H r j := by
    have := Int.mul_nonneg (show 0≤j-q by omega) (show 0≤2*r-1 by omega)
    unfold H;grind
  obtain ⟨p,t⟩:=h
  have e:= (bounds hx p)
  have m : cl A (j-i)≤cl x (q-i) := by
    have :=Int.mul_le_mul_of_nonneg_left (show q-i≤j-i by omega) (show 0≤cl x (q-i) by omega)
    exact top ha (by omega) (by omega)
  have y:=Int.mul_le_mul_of_nonneg_left m b
  rw [show q-(q-i)=i by omega] at t
  unfold fit;rw [show j-(j-i)=i by omega];omega

theorem curve (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : 14≤t (k+1))
    (u : b (k+1)<a (k+1)) :
    (t k≤t (k+1) → b (k+1)-b k ≤ b (k+2)-b (k+1)) ∧
    (t (k+1)≤t k → a (k+1)-a (k+2) ≤ a k-a (k+1)) := by
  obtain ⟨x,y⟩:=mono s d i l h u
  have f:=s.go k (by omega)
  have g:=s.go (k+1) i
  have h0:=s.on k (by omega)
  have h1:=s.on (k+1) (by omega)
  have h2:=s.on (k+2) (by omega)
  constructor
  · intro e
    by_cases z : b (k+1)≤b k
    · omega
    let I := b (k+1)-b k
    have q : fit r (t k) (a k) (b (k+1)) (t k-I) := by
      rw [show t k-I=b k+t k-b (k+1) by unfold I;omega]
      exact own f
    have v:= expand f.hr l e f.hx f.hz g.hx (by omega) y (by unfold I;omega) q
    have r1 : b (k+1)≤b (k+2)-I := by
      apply tightB s d i l h (by unfold I;omega)
      rw [show b (k+2)-I+t (k+1)-b (k+2)=t (k+1)-I by omega];exact v
    unfold I at r1;omega
  intro e
  by_cases z : a (k+1)≤a (k+2)
  · omega
  let I:=a (k+1)-a (k+2)
  have q : fit r (t (k+1)) (b (k+2)) (a (k+1)) (t (k+1)-I) := by
    rw [show t (k+1)-I=a (k+2)+t (k+1)-a (k+1) by unfold I;omega]
    exact own (invert g)
  have v:=expand f.hr h e h2.1 g.hx f.hz y (Int.le_of_lt x) (by unfold I;omega) q
  have r1 : a (k+1)≤a k-I := by
    apply tightA s d i l h (by unfold I;omega)
    rw [show a k-I+t k-a k=t k-I by omega];exact v
  unfold I at r1;omega
end E612.Shore
