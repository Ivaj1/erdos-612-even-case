import SweepTrade
namespace E612.Corridor
open Contacts
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {r t p q w L x y z R P W i j k n C d a b u v A B : Int}

def bound (M a b : Int) := 0≤a ∧ a≤M ∧ 0≤b ∧ b≤M ∧ 0<a+b

theorem det {M : Int} (h : bound M x y) (g : bound M z w) :
    -(M*M)≤x*w-z*y ∧ x*w-z*y≤M*M := by
  unfold bound at *
  have a1 := Int.mul_nonneg h.1 g.2.2.1
  have b1 := Int.mul_nonneg g.1 h.2.2.1
  have a2 := Int.mul_le_mul_of_nonneg_right h.2.1 g.2.2.1
  have b2 := Int.mul_le_mul_of_nonneg_right g.2.1 h.2.2.1
  have a3 := Int.mul_le_mul_of_nonneg_left g.2.2.2.1 (show 0≤M by omega)
  have b3 := Int.mul_le_mul_of_nonneg_left h.2.2.2.1 (show 0≤M by omega)
  omega

def Zero (x y z w p q i j k : Int) := i*x+j*z+k*p=0 ∧ i*y+j*w+k*q=0
def small (M i : Int) := -(M*M)≤i ∧ i≤M*M
def leading (i j k : Int) := i<0 ∨ (i=0 ∧ j<0) ∨ (i=0 ∧ j=0 ∧ k<0)

theorem kernel {M : Int} (h : bound M x y) (g : bound M z w) (f : bound M p q) :
    ∃ i j k, Zero x y z w p q i j k ∧ small M i ∧ small M j ∧ small M k ∧ (i≠0 ∨ j≠0 ∨ k≠0) := by
  have a0 := det h g; have b0 := det g f; have c0 := det f h
  by_cases d : x*w-z*y=0
  · unfold bound at h g f
    have p0 := Int.mul_nonneg (show 0≤M by omega) (show 0≤M-1 by omega)
    have p1 : M≤M*M := by grind
    by_cases u : 0<x
    · refine ⟨z,-x,0,?_,?_,?_,?_,?_⟩ <;> first | (unfold Zero;grind) | (unfold small;omega) | omega
    refine ⟨w,-y,0,?_,?_,?_,?_,?_⟩ <;> first | (unfold Zero;grind) | (unfold small;omega) | omega
  exact ⟨z*q-p*w,p*y-x*q,x*w-z*y,by unfold Zero;grind,b0,c0,a0,.inr (.inr d)⟩

theorem improve {M : Int} (h : bound M x y) (g : bound M z w) (f : bound M p q)
    (a b c U V W : Int) (A : M*M≤U) (B : M*M≤V) (D : M*M≤W) :
    ∃ i j k, Zero x y z w p q i j k ∧ 0≤U+i ∧ 0≤V+j ∧ 0≤W+k ∧
      (i*a+j*b+k*c<0 ∨ (i*a+j*b+k*c=0 ∧ leading i j k)) := by
  obtain ⟨i,j,k,l,e,s,t,u⟩ := kernel h g f
  unfold small at e s t
  by_cases d : i*a+j*b+k*c<0 ∨ (i*a+j*b+k*c=0 ∧ leading i j k)
  · exact ⟨i,j,k,l,by omega,by omega,by omega,d⟩
  refine ⟨-i,-j,-k,by unfold Zero at *;grind,by omega,by omega,by omega,?_⟩
  unfold leading at *
  simp only [Int.neg_mul]
  omega

end E612.Corridor
