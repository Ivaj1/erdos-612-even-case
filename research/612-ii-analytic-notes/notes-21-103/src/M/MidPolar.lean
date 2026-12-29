import MidVertices
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}


variable {a b u v m K : Int}

theorem mix {u1 v1 m1 u2 v2 m2 d : Int} (c : 0<d) (hk : 0≤K)
    (s : a*u1+b*v1≤K*m1) (t : a*u2+b*v2≤K*m2)
    (h : 0≤x) (l : 0≤y) (j : x*m1+y*m2≤d*m)
    (i : d*u=x*u1+y*u2) (o : d*v=x*v1+y*v2) : a*u+b*v≤K*m := by
  have := Int.mul_le_mul_of_nonneg_left s h
  have := Int.mul_le_mul_of_nonneg_left t l
  have := Int.mul_le_mul_of_nonneg_left j hk
  have := congrArg (fun z => a*z) i
  have := congrArg (fun z => b*z) o
  apply Int.le_of_mul_le_mul_left (a:=d) _ c
  grind

theorem fan (e : hull u v m) (hu : 0≤u) (s : faces a b K) (t : faces (-a) b K) :
    a*u+b*v≤K*m := by
  unfold hull half at e
  unfold faces at s t
  by_cases e0 : 0≤(8)*v-(2)*u
  · apply mix (d:=208) (x:=(8)*v-(2)*u) (y:=(26)*u-(0)*v)
      (u1:=0) (v1:=26) (m1:=1) (u2:=8) (v2:=2) (m2:=1) <;> omega
  by_cases e1 : 0≤(19)*v-(-1)*u
  · apply mix (d:=46) (x:=(19)*v-(-1)*u) (y:=(2)*u-(8)*v)
      (u1:=8) (v1:=2) (m1:=1) (u2:=19) (v2:=-1) (m2:=4) <;> omega
  by_cases e2 : 0≤(25)*v-(-9)*u
  · apply mix (d:=146) (x:=(25)*v-(-9)*u) (y:=(-1)*u-(19)*v)
      (u1:=19) (v1:=-1) (m1:=4) (u2:=25) (v2:=-9) (m2:=9) <;> omega
  by_cases e3 : 0≤(35)*v-(-23)*u
  · apply mix (d:=260) (x:=(35)*v-(-23)*u) (y:=(-9)*u-(25)*v)
      (u1:=25) (v1:=-9) (m1:=9) (u2:=35) (v2:=-23) (m2:=20) <;> omega
  by_cases e4 : 0≤(32)*v-(-22)*u
  · apply mix (d:=34) (x:=(32)*v-(-22)*u) (y:=(-23)*u-(35)*v)
      (u1:=35) (v1:=-23) (m1:=20) (u2:=32) (v2:=-22) (m2:=19) <;> omega
  apply mix (d:=1408) (x:=(-32)*v-(-22)*u) (y:=(-22)*u-(32)*v)
      (u1:=32) (v1:=-22) (m1:=19) (u2:=-32) (v2:=-22) (m2:=19) <;> omega

theorem dual (e : hull u v m) (s : faces a b K) (t : faces (-a) b K) :
    a*u+b*v≤K*m := by
  by_cases h : 0≤u
  · exact fan e h s t
  have p : hull (-u) v m := ⟨e.2,by rw [Int.neg_neg];exact e.1⟩
  have c := fan p (by omega) t (by rw [Int.neg_neg];exact s)
  grind

theorem optimal {a b K : Int} :
    (∀ {r L x y z R p q w}, Jump r L x y z R p q w → 29≤p+q+w →
      a*(p-w)+b*(2*q-p-w)≤K*(p+q+w-27)) ↔ faces a b K ∧ faces (-a) b K := by
  constructor
  · intro e; exact necessary (fun t i => e t i)
  intro h r L x y z R p q w s e
  exact dual (polytope s e) h.1 h.2
end E612.Mid
