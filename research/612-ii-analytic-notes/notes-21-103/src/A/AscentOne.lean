import AscentWing
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

theorem sums (s : Word r a u) (pa : per (3*k+1) a)
    (bad : total a 0 (3*k+1)<9*r*(3*k+1:Nat)) (i : Nat) :
    phase r a i k≤9*k-18*r+S a i+7 ∧ phase r a (i+1) k≤9*k+9*r-a i-1 := by
  have t:=s.triple (i+3*k)
  have f:=s.hu (i+3*k)
  rw [show i+3*k+1=i+(3*k+1) by omega,show i+3*k+2=i+1+(3*k+1) by omega,pa,pa] at t
  rw [show i+3*k+1=i+(3*k+1) by omega] at f
  have y:=around pa i
  have c:=y
  rw [join,show total a (i+3*k) 1=a (i+3*k) by simp [total]] at y
  rw [show 3*k+1=Nat.succ (3*k) by omega,total] at c
  rw [show ((3*k+1:Nat):Int)=3*(k:Int)+1 by omega] at bad
  change a i+total a (i+1) (3*k)=total a 0 (3*k+1) at c
  unfold phase S;grind

def inside (r : Int) (a u : HalfCore.Seq) (i : Nat) :=
  Span r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4)) (u (i+1)) (u (i+2)) (u (i+3))

theorem first (s : Word r a u) (hr : 45≤r) (g : phase r a (i+1) k≤9*k+9*r-a i-1)
    (t : 4*(k:Int)≤5*r) (e : m<k) : inside r a u (i+3*m) := by
  let j:=i+3*m
  have z :=slide r a i (m+1)
  have h :=mass s i (m+1)
  have l :=residual s (i+1) (show m+1≤k from e)
  have a0:=mass s (i+1) m
  rw [grow s,show i+1+3*m+1=j+2 by unfold j;omega] at l
  rw [grow (j:=i+1) s,show i+1+3*m+1=j+2 by unfold j;omega,
    show i+3*(m+1)=j+3 by unfold j;omega] at z
  have b:=s.triple j;have c:=s.triple (j+1);have d:=s.triple (j+2)
  have p:=s.hu (j+1);have v:=s.hu (j+2);have w:=s.hu j
  have n:=Ledger.pair s (j+1);have q:=Ledger.pair s j
  have x:=s.ha (j+2);have y:=s.ha (j+3);have f:=s.ha i
  simp only [Nat.add_assoc,Nat.reduceAdd] at c d p v n
  change inside r a u j
  exact ⟨hr,s.ha j,s.ha (j+1),x,y,s.ha (j+4),w,p,v,by omega,by omega,by omega,q,by grind,by omega,by omega⟩
end E612.Ascent
