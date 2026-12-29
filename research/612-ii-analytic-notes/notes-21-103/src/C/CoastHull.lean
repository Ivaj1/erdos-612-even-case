import CoastSpan
import MidPolar
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} 


def leanSide (u v m : Int) :=
  3*u+v≤26*m ∧ 3*u-v≤19*m ∧ u-v≤5*m ∧ 27*u-71*v≤146*m ∧
    27*u-185*v≤260*m ∧ 3*u-25*v≤34*m ∧ -19*v≤22*m

def body (u v m : Int) := leanSide u v m ∧ leanSide (-u) v m

theorem newSide (s : Jump r L x y z R p q w) (e : 29≤p+q+w) (g : ¬tip p q w) :
    leanSide (p-w) (2*q-p-w) (p+q+w-27) := by
  have l := below s;have f := facets s e
  have := s.hp;have := s.hw
  unfold low at l; unfold half at f; unfold tip at g
  unfold leanSide
  by_cases j : q≤11
  · rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega
  omega

theorem newHull (s : Jump r L x y z R p q w) (e : 29≤p+q+w) (g : ¬tip p q w) :
    body (p-w) (2*q-p-w) (p+q+w-27) := by
  have k := newSide s e g
  have l := newSide (undo s) (by omega) (by unfold tip at *;omega)
  exact ⟨k,by rw [show -(p-w)=w-p by omega,show 2*q-p-w=2*q-w-p by omega,show p+q+w=w+q+p by omega];exact l⟩

def slopes (a b K : Int) := 26*b≤K ∧ 15*a+7*b≤2*K ∧ 14*a+4*b≤2*K ∧
    19*a-b≤4*K ∧ 25*a-9*b≤9*K ∧ 35*a-23*b≤20*K ∧ 32*a-22*b≤19*K

variable {a b u v m : Int}

theorem sector (e : body u v m) (hu : 0≤u) (s : slopes a b K) (t : slopes (-a) b K) :
    a*u+b*v≤K*m := by
  unfold body leanSide at e
  unfold slopes at s t
  by_cases z0 : 0≤15*v-7*u
  · apply mix (d:=390) (x:=15*v-7*u) (y:=26*u)
      (u1:=0) (v1:=26) (m1:=1) (u2:=15) (v2:=7) (m2:=2) <;> omega
  by_cases z1 : 0≤14*v-4*u
  · apply mix (d:=38) (x:=14*v-4*u) (y:=7*u-15*v)
      (u1:=15) (v1:=7) (m1:=2) (u2:=14) (v2:=4) (m2:=2) <;> omega
  by_cases z2 : 0≤19*v+u
  · apply mix (d:=90) (x:=19*v+u) (y:=4*u-14*v)
      (u1:=14) (v1:=4) (m1:=2) (u2:=19) (v2:=-1) (m2:=4) <;> omega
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

theorem supporting (e : body u v m) (s : slopes a b K) (t : slopes (-a) b K) :
    a*u+b*v≤K*m := by
  by_cases h : 0≤u
  · exact sector e h s t
  have p : body (-u) v m := ⟨e.2,by rw [Int.neg_neg];exact e.1⟩
  have c := sector p (by omega) t (by rw [Int.neg_neg];exact s)
  grind

end E612.Coast
