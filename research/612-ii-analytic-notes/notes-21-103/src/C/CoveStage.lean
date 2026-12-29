import CoveRoot
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem pass (s : Stage r A B C D p q w k N) (g : door r A B) :
    door r C D ∧ 0≤C+4*D-(A+4*B) := by
  obtain ⟨l,i⟩:=late (Lake.paid s) ((none _ _ _).mpr g)
  have :=s.debit
  refine ⟨raised (by omega) i,?_⟩
  have :=floor (r:=r) (x:=C) (h:=0- -k) (by omega)
  unfold reserve at l;rw [nil4] at l;omega

theorem portion (s : Stage r A B C D p q w k N) (g : door r A B) (d : 0<k) :
    k*(4*(q-p)-(q-w))≤(27-p-q-w)*(4*(D-B)-(A-C)) := by
  obtain ⟨y,z,R,u,h,n,t,f,_⟩:=s.step
  have b:=Lake.roof t
  have a:=s.start;have v:=s.debit
  have rt : barrier r A B 0 := (none _ _ _).mpr g
  have e:=(late t (tailBound u.toStep a b.1 (by omega) rt)).1
  unfold reserve at e
  rw [Int.sub_self,nil4] at e
  have :=horizontal u.toStep a
  have hr:=u.hr;have :=u.right;have :=u.left
  have o:=transfer4 (r:=r) (x:=A) (R:=R) (m:= -h) (h:=0) (by omega) (by omega)
    (by omega) (by omega)
  rw [nil4,show 0- -h=h by omega,Int.mul_neg] at o
  have l : 0≤8*(q-p)-2*(q-w)+Sea.charge r A*(p+q+w-27) := by
    by_cases v0 : 2*q-p-w<19*(27-p-q-w)
    · have hL:=(slow u.toStep (by omega) a g v0).1.1
      have :=lowTotal u.toStep (by omega)
      exact Sea.losses u.toStep (by omega) (by omega)
    have :=fast u.toStep (by omega) a g (by omega)
    unfold Sea.charge;(repeat' split) <;> omega
  rw [show p+q+w-27= -(27-p-q-w) by omega,Int.mul_neg] at l
  have t1 : 8*(q-p)-2*(q-w)-Sea.charge r A*h≤8*(D-B)-2*(A-C) := by omega
  have t3 :=weighted (k:=k) (v:=27-p-q-w) t1 (by omega) (by omega) b.1 (by omega)
  apply Int.le_of_mul_le_mul_left _ (by decide : (0:Int)<2)
  grind

theorem raiseBy (s : Stage r A B C D p q w k N) (g : door r A B) (d : 0<k)
    (j : a*(27-p-q-w)≤4*(q-p)-(q-w)) : a*k≤C+4*D-(A+4*B) := by
  have :=Int.mul_le_mul_of_nonneg_left j s.debit
  have :=portion s g d;have :=Lake.first s
  apply Int.le_of_mul_le_mul_left _ (by omega : 0<27-p-q-w)
  grind

theorem nine (s : Stage r A B C D p q w k N) (g : door r A B) :
    9*k≤C+4*D-(A+4*B) := by
  have h:=Lake.first s
  by_cases d : 0<k
  · obtain ⟨y,z,R,u,_⟩:=s.step
    exact raiseBy s g d (price u.toStep (by omega) s.start g)
  have :=pass s g;omega
end E612.Cove
