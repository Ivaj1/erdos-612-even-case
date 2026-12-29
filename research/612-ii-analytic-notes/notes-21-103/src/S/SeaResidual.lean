import SeaDescent
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


theorem nil4 (r A : Int) : pay4 r A 0=0 := by unfold pay4 fee;omega

theorem weighted (a : X-c*h≤Y) (b : 0≤X-c*v) (i : 0≤v) (j : 0≤h) (t : k=v-h) :
    k*X≤v*Y := by
  subst k
  have :=Int.mul_le_mul_of_nonneg_right a i
  have :=Int.mul_nonneg b j
  grind

theorem limit4 (s : Stage r A B C D p q w k N) (g : r≤B) (x0 : 2*A≤15*r) :
    4*(D-B)≥A-C+6*k ∧
    k*(4*(q-p)-(q-w))≤(27-p-q-w)*(4*(D-B)-(A-C)) := by
  obtain ⟨y,z,R,u,h,n,t,f,_⟩:=s.step
  have b:=Lake.roof t
  have a:=s.start;have v:=s.debit
  have rt : root r A B 0 := by unfold root Lake.credit;rw[Lake.zero];omega
  have z0: r≤z := (nextRoot u.toStep a (h:=0) (by omega) (by omega) rt).2.1
  have e:=late t (tailBound u.toStep a b.1 (by omega) rt)
  rw [Int.sub_self,nil4] at e
  have :=horizontal u.toStep a
  have hr:=u.hr;have :=u.right;have :=u.left
  have d:=transfer4 (r:=r) (x:=A) (R:=R) (m:= -h) (h:=0) (by omega) (by omega)
    (by omega) (by omega)
  rw [nil4,show 0- -h=h by omega,Int.mul_neg] at d
  have l:=localCost u.toStep a z0 x0
  rw [show p+q+w-27= -(27-p-q-w) by omega,Int.mul_neg] at l
  have t1 : 8*(q-p)-2*(q-w)-charge r A*h≤8*(D-B)-2*(A-C) := by omega
  have t2 : 12≤charge r A := by unfold charge;(repeat' split) <;> omega
  have := Int.mul_nonneg (show 0≤Sea.charge r A - 12 by omega) v
  have :=congrArg (fun z => charge r A*z) f
  constructor
  · grind
  have t3 :=weighted (k:=k) (v:=27-p-q-w) t1 (by omega) (by omega) b.1 (by omega)
  apply Int.le_of_mul_le_mul_left _ (by decide : (0:Int)<2)
  grind

theorem portion4 (s : Stage r A B C D p q w k N) (d : 0<k) (g0 : r≤B) (x0 : 2*A≤15*r) :
    ∃ τ : Rat, 0≤τ ∧ τ≤1 ∧ (27-(p:Rat)-q-w)*τ=k ∧
    ((q:Rat)-w)*τ≤(A:Rat)-C ∧ ((q:Rat)-p)*τ≤(D:Rat)-B ∧
    (A:Rat)-C-((q:Rat)-w)*τ ≤ 4*((D:Rat)-B-((q:Rat)-p)*τ) := by
  have :=Lake.first s
  let v : Rat:=27-(p:Rat)-q-w
  have e : 0<v := by
    have :=Rat.intCast_lt_intCast.mpr (by omega : 0<27-p-q-w)
    unfold v;grind
  have g : (k:Rat)≤v := by
    have :=Rat.intCast_le_intCast.mpr (by omega : k≤27-p-q-w)
    unfold v;grind
  obtain ⟨i,j,h⟩:=portion e (by have :=Rat.intCast_lt_intCast.mpr d;grind) g
  refine ⟨_,i,j,h,?_,?_,?_⟩
  · have :=Rat.intCast_le_intCast.mpr (ratio s).1
    apply Rat.le_of_mul_le_mul_left _ e
    unfold v at *;grind
  · have :=Rat.intCast_le_intCast.mpr (ratio s).2
    apply Rat.le_of_mul_le_mul_left _ e
    unfold v at *;grind
  · have :=Rat.intCast_le_intCast.mpr (limit4 s g0 x0).2
    apply Rat.le_of_mul_le_mul_left _ e
    have :=congrArg (fun z => z*(4*((q:Rat)-p)-((q:Rat)-w))) h
    unfold v at *;grind
end E612.Sea
