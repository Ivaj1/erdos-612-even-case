import LakeWalk
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

structure Stage (r A B C D p q w k N : Int) : Prop where
  start : B≤A
  step : ∃ y z R, Window r B A y z R p q w ∧
    ∃ h n, Below r R z C D h n h ∧ p+q+w-27+h= -k ∧ max 0 (27-p-q-w)+n=N
  debit : 0≤k

theorem first (s : Stage r A B C D p q w k N) :
    1≤p ∧ 1≤w ∧ 14≤q ∧ p+q+w≤27 ∧ 0≤k ∧ k≤27-p-q-w ∧
    1≤A ∧ 1≤B ∧ sector r A B ∧ D≤C ∧ 16≤r := by
  obtain ⟨y,z,R,u,h,n,t,f,_⟩ := s.step
  have := roof t;have := s.debit;have := lowTotal u.toStep (by omega)
  exact ⟨u.hp,u.hw,by omega,by omega,by omega,by omega,u.hx,u.hL,u.start,
    (Bank.ends (forget t)).2.1,u.hr⟩

theorem relax (t : Below r A B C D M N h) (g : h≤k) : Below r A B C D M N k := by
  induction t generalizing k with
  | stop a b => exact .stop a (by omega)
  | move a b s t ih => exact .move a (by omega) s (ih (by omega))

theorem paid (s : Stage r A B C D p q w k N) : Below r A B C D (-k) N 0 := by
  obtain ⟨y,z,R,u,h,n,t,f,g⟩ := s.step
  have b := roof t;have := s.debit
  have v : Below r R z C D h n (0-(p+q+w-27)) := relax t (by omega)
  exact shiftRoad (.move s.start (by omega) u v) rfl f g

theorem priceLimit (s : Stage r A B C D p q w k N) :
    p+2*q-27+k≤A-C ∧ 10*(q-p)-(q-w)-rate r A*(27-p-q-w-k)≤10*(D-B)-(A-C) ∧
    0≤10*(q-p)-(q-w)-rate r A*(27-p-q-w) := by
  obtain ⟨y,z,R,u,h,n,t,f,_⟩ := s.step
  have := roof t;have := s.debit;have := u.right;have := u.left
  have := horizontal u.toStep s.start
  have l := prepaid t
  have e := transfer (r:=r) (x:=A) (R:=R) u.hr (h:=0)
    (m:= -h) (by omega) (by omega) (by omega)
  rw [zero,show 0- -h=h by omega,Int.mul_neg] at e
  have b := localCost u.toStep s.start
  rw [show 27-p-q-w-k=h by omega,show 27-p-q-w= -(p+q+w-27) by omega,Int.mul_neg]
  omega

theorem order (s : Stage r A B C D p q w k N) :
    k+2≤A-C ∧ k+1≤D-B ∧ A-C+10*k≤10*(D-B) := by
  obtain ⟨y,z,R,u,h,n,t,f,_⟩ := s.step
  have := horizontal u.toStep s.start
  have := s.debit;have := priceLimit s;have := drop (paid s)
  omega

theorem ratio (s : Stage r A B C D p q w k N) :
    (q-w)*k≤(A-C)*(27-p-q-w) ∧
    (q-p)*k≤(D-B)*(27-p-q-w) := by
  obtain ⟨y,z,R,u,h,n,t,f,_⟩ := s.step
  have := horizontal u.toStep s.start
  have := roof t;have := s.debit
  obtain ⟨b,a,c⟩ := priceLimit s
  have e := Int.mul_nonneg (show 0≤p+2*q-27 by omega) (show 0≤27-p-q-w-k by omega)
  have := Int.mul_le_mul_of_nonneg_right b (show 0≤27-p-q-w by omega)
  have := Int.mul_le_mul_of_nonneg_right a (show 0≤27-p-q-w by omega)
  have := Int.mul_nonneg c (show 0≤27-p-q-w-k by omega)
  grind
end E612.Lake
