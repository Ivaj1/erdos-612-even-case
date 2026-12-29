import LinkSlope
namespace E612.Link
open Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g α β : Nat → Rat}




theorem line (s : Word 9 r a u) {i k : Nat} (v : segment (chooseMark r a) i k) :
    (((k:Int)*31*(3*r-1)+(15*r+4)*(delta a (i+3*k)-delta a i):Int):Rat) ≤
      27*charge (fee r u) i k := by
  induction k generalizing i with
  | zero => rw [charge];simp only [Nat.mul_zero,Nat.add_zero];grind
  | succ k ih =>
    have := ih (tail v).2
    have b := Rat.intCast_le_intCast.mpr (localCost s i (tail v).1.1)
    rw [charge,show i+3*(k+1)=i+3+3*k by omega]
    have := congrArg (fun t : Int => (15*r+4)*t)
      (show (delta a (i+3)-delta a i)+(delta a (i+3+3*k)-delta a (i+3))=
         delta a (i+3+3*k)-delta a i by omega)
    unfold fee at *;grind

theorem loop (s : Word 9 r a u) (d : Period n a) (i : Nat)
    (v : segment (chooseMark r a) i n) :
    (((n:Int)*31*(3*r-1):Int):Rat) ≤ 27*charge (fee r u) i n := by
  have := line s v
  have q : delta a (i+3*n)=delta a i := by
    unfold delta
    rw [show i+3*n+1=i+1+n+n+n by omega,show i+3*n=i+n+n+n by omega,d,d,d,d,d,d]
  rw [q,Int.sub_self,Int.mul_zero,Int.add_zero] at this
  exact this

theorem loopPaid (s : Word 9 r a u) (d : Period n a) (i : Nat)
    (v : segment (chooseMark r a) i n) : 0≤charge (fee r u) i n := by
  have := loop s d i v
  have hr := s.hr
  have := Rat.intCast_le_intCast.mpr
    (Int.mul_nonneg (show 0≤(n:Int)*31 by omega) (show 0≤3*r-1 by omega))
  grind

theorem span (s : Word 9 r a u) {i k : Nat} (l : chooseMark r a i)
    (v : segment (chooseMark r a) i k) (j : charge (fee r u) i k<0) :
    (k:Int)*31*(3*r-1)<(15*r+4)*(delta a i-delta a (i+3*k)) ∧
    0<delta a i-delta a (i+3*k) ∧
    (k:Int)*31*(3*r-1)<(15*r+4)*(27*r-12) := by
  have b := line s v
  have hr := s.hr
  have f := reached v l
  have h1 := s.ha i;have h2:=s.ha (i+3*k+1)
  have u : delta a i-delta a (i+3*k)≤27*r-12 := by
    unfold chooseMark sector at l f;unfold delta;omega
  have t : (k:Int)*31*(3*r-1)<(15*r+4)*(delta a i-delta a (i+3*k)) := by
    by_cases l : (15*r+4)*(delta a i-delta a (i+3*k))≤(k:Int)*31*(3*r-1)
    · have := Rat.intCast_le_intCast.mpr l;grind
    omega
  have := Int.mul_le_mul_of_nonneg_left u (show 0≤15*r+4 by omega)
  refine ⟨t,?_,by omega⟩
  by_cases e : delta a i-delta a (i+3*k)≤0
  · have := Int.mul_le_mul_of_nonneg_left e (show 0≤15*r+4 by omega)
    have := Int.mul_nonneg (show 0≤(k:Int)*31 by omega) (show 0≤3*r-1 by omega)
    omega
  omega
end E612.Link
