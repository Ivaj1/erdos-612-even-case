import LagoonJoin
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

theorem advance (s : Below r x L A B M N h) (g : 2*(x+h)≤15*r) :
    acc7 r x L h ≤ acc7 r A B (h-M) := by
  induction s with
  | stop a b => simp
  | @move L x y z R p q w A B M N h d b s t ih =>
    have u : p+q+w-27≤h := by have :=(roof t).1;omega
    have :=horizontal s.toStep d;have :=s.right
    have f:=ok7.move s.toStep d (by omega) trivial b u
    have t1:=ih (by omega)
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega]
    omega

theorem charged (s : Stage r A B C D p q w k N) (g : 2*A≤15*r)
    (e : v=27-p-q-w) :
    576*(v*A-k*(q-w))+g7 (v*r) (v*B+k*(q-p))≤v*(576*C+g7 r D) := by
  obtain ⟨y,z,R,u,h,n,t,f,b⟩:=s.step
  have :=s.debit;have :=roof t
  have :=u.right;have :=horizontal u.toStep s.start
  have a:=advance t (by omega)
  rw [Int.sub_self,ok7.start] at a
  have f1:=ok7.part u.toStep s.start g trivial e s.debit (by omega)
  rw [show v-k=h by omega] at f1
  exact Int.le_trans f1 (Int.mul_le_mul_of_nonneg_left a (by omega))

theorem zeroNet (s : Stage r A B C D p q w 0 N) (g : 2*A≤15*r) :
    576*A+g7 r B≤576*C+g7 r D := by
  have :=advance (paid s) (by omega)
  simpa only [Int.neg_zero,Int.sub_self,ok7.start] using this

theorem freeEnd (hr : 16≤r) (g : 0≤h) (x L : Int) :
    acc7 r x L h+2016*h≤576*x+g7 r L := by
  have a:=ordered hr g x L
  have : 2016*h≤pay7 r x L h := by unfold pay7;omega
  unfold acc7 acc6 acc5 acc4 acc3 acc2 acc1 acc0 meet
    field0 field1 field2 field3 field4 field5 field6 field7 plane
    g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 line
  omega

theorem estimate (hr : 16≤r) (s : Below r x L A B M N 0) (g : 2*x≤15*r) :
    576*(x-A)-2016*M≤g7 r B-g7 r L := by
  have f:=advance s (by omega)
  rw [ok7.start] at f
  have :=freeEnd hr (h:=0-M) (by have:=roof s;omega) A B
  omega
end E612.Lagoon
