import LagoonCredit
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

def value (x L : Int) := 48*(12*x+102*L)

theorem walk (s : Below r x L A B M N h) (g : 2*(x+h)≤15*r) :
    2*(A+(h-M))≤15*r ∧ value x L-credit r x L h ≤ value A B-credit r A B (h-M) := by
  induction s with
  | stop a b => simp [g]
  | @move L x y z R p q w A B M N h d b s t ih =>
    have u : p+q+w-27≤h := by have :=(roof t).1;omega
    have :=horizontal s.toStep d;have :=s.right;have :=s.left
    have bd : 2*x≤15*r := by omega
    obtain ⟨i,j⟩:=bands s.toStep bd d
    have f:=shift s.hr s.hL (by omega) i j b u
    have e:=price s.toStep bd d
    have t1:=ih (by omega)
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega]
    unfold value at *
    unfold due at e;omega

theorem transport (s : Below r x L A B M N 0) (g : 2*x≤15*r) :
    2*(x-A)-17*(B-L)≤17*M := by
  have t:=(walk s (by omega)).2
  rw [clear,Int.zero_sub] at t
  have :=lower (h:= -M) (by have :=roof s;omega) r A B
  unfold value at t
  omega

theorem prepaid (s : Below r x L A B h N h) (g : 2*(x+h)≤15*r) :
    value x L-credit r x L h≤value A B := by
  have t:=(walk s g).2
  rwa [Int.sub_self,clear,Int.sub_zero] at t

theorem all (s : Below r x L A B M N 0) : 2*(x-A)-17*(B-L)≤17*M := by
  generalize e : (0:Int)=h at s
  induction s with
  | stop a b => omega
  | @move L x y z R p q w A B M N h d b u t ih =>
    by_cases a : p+q+w≤26
    · exact transport (Below.move d (by omega) u (by rw [e];exact t)) (Bank.size u.toStep a).2.2.1
    have :=(roof t).1
    have g : p+q+w=27 := by omega
    have :=ih (by omega)
    have :=lowTotal u.toStep (by omega)
    have :=u.hp;have :=u.hw;have :=u.right;have :=u.left
    omega

theorem bound (s : Stage r A B C D p q w k N) :
    2*(A-C)+17*k≤17*(D-B) := by
  have := all (paid s);omega

theorem residual (s : Stage r A B C D p q w k N) :
    (17*(q-p)-2*(q-w))*k≤(17*(D-B)-2*(A-C))*(27-p-q-w) := by
  obtain ⟨y,z,R,u,h,n,t,f,b⟩:=s.step
  have :=s.debit;have :=roof t
  suffices hh : p+q+w≤26 →
      (17*(q-p)-2*(q-w))*k≤(17*(D-B)-2*(A-C))*(27-p-q-w) by
    by_cases v : p+q+w≤26
    · exact hh v
    rw [show k=0 by omega,show 27-p-q-w=0 by omega,Int.mul_zero,Int.mul_zero]
    exact Int.le_refl _
  intro a
  have g:=(Bank.size u.toStep a).2.2.1
  have :=u.right;have :=u.left;have :=horizontal u.toStep s.start
  have tt:=prepaid t (by omega)
  have ⟨i,j⟩:=bands u.toStep g s.start

  have tf:=shift (x:=A) (L:=B) (R:=R) (z:=z) u.hr u.hL (m:= -h) (h:=0) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [clear,Int.zero_sub,Int.neg_neg] at tf
  have t0:=price u.toStep g s.start
  have v1 : 6*(17*(q-p)-2*(q-w))≥slope r A B*(27-p-q-w) := by unfold due at t0;grind
  have v2 : 6*(17*(q-p)-2*(q-w))≤6*(17*(D-B)-2*(A-C))+slope r A B*h := by
    unfold value at tt;grind
  have :=Int.mul_le_mul_of_nonneg_right v1 (show 0≤h by omega)
  have :=Int.mul_le_mul_of_nonneg_right v2 (show 0≤27-p-q-w by omega)
  have :=congrArg (fun y => y*(17*(q-p)-2*(q-w))) f
  have :=congrArg (fun y => y*(slope r A B*h)) f
  grind
end E612.Lagoon
