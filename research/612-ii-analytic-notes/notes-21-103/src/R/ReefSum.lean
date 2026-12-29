import ReefUnit
namespace E612.Reef
open Bridge Harbor Link Hill
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r A B : Int} {i j n k m : Nat} {a u : Harbor.Seq}

def massAt (u : Harbor.Seq) (i k : Nat) := HalfCore.total u (i+1) k-9*(k:Int)

theorem adding (u : Harbor.Seq) (i k n : Nat) :
    massAt u i (k+n)=massAt u i k+massAt u (i+k) n := by
  unfold massAt
  rw [HalfCore.join,show i+1+k=i+k+1 by omega]
  omega

theorem netSum (u : Harbor.Seq) (i k : Nat) : massAt u i (3*k) = net u i k := by
  induction k generalizing i with
  | zero => simp [massAt,HalfCore.total,net,earn,loss]
  | succ k ih =>
    rw [show 3*(k+1)=3+3*k by omega,adding,ih]
    unfold net
    rw [earn,loss]
    unfold massAt diff
    simp only [HalfCore.total,Nat.add_assoc,Nat.reduceAdd]
    omega

theorem arc (s : Word 9 r a u) (i k : Nat) :
    (3*r-1)*massAt u i k+delta a (i+k)-delta a i =
      3*(r*HalfCore.total u (i+1) k-HalfCore.total a (i+1) k) := by
  induction k generalizing i with
  | zero => simp [massAt,HalfCore.total]
  | succ k ih =>
    have t := ih (i+1)
    have f := s.triple i
    rw [show i+(k+1)=i+1+k by omega]
    unfold massAt delta at *
    simp only [HalfCore.total, Nat.add_assoc, Nat.reduceAdd] at *
    grind

theorem periodBad (s : Word 9 r a u) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (bad : HalfCore.total a 0 n<r*9*n) (i : Nat) : massAt u i n<0 := by
  have t := arc s i n
  have e : delta a (i+n)=delta a i := by
    unfold delta;rw [show i+n+1=i+1+n by omega,pa,pa]
  rw [e,HalfCore.around pu,HalfCore.around pa] at t
  unfold massAt at *
  rw [HalfCore.around pu] at *
  have x : HalfCore.total u 0 n-9*(n:Int)=3*(HalfCore.total a 0 n-r*9*n) := by grind
  have b := Int.mul_neg_of_pos_of_neg (show (0:Int)<3 by decide)
    (show HalfCore.total a 0 n-r*9*n<0 by omega)
  omega

def bodySum (a u : Harbor.Seq) (r : Int) (i : Nat) : Nat → Rat
 | 0 => 0
 | k+1 => body a u r i + bodySum a u r (i+1) k

theorem evalBody (hr : 16≤r) (a u : Harbor.Seq) (i k : Nat) :
    bodySum a u r i k = rate r * ((r:Rat)*HalfCore.total u (i+1) k-HalfCore.total a (i+1) k) := by
  induction k generalizing i with
  | zero => simp [bodySum,HalfCore.total];grind
  | succ k ih =>
    have h : body a u r i=rate r*((r:Rat)*u (i+1)-a (i+1)) := by
      have e := (scaling hr).2.1
      have := congrArg (fun j => j*(u (i+1):Rat)) e
      have := congrArg (fun j => j*(u (i+1):Rat)*eps r) e
      unfold body rate U X;grind
    rw [bodySum,h,ih,HalfCore.total,HalfCore.total];grind

theorem costBody (s : Word 9 r a u) (i k : Nat) :
    3*bodySum a u r i k = rate r *
      ((3*(r:Rat)-1)*massAt u i k+(delta a (i+k):Rat)-delta a i) := by
  have h := congrArg (fun l : Int => rate r*(l:Rat)) (arc s i k)
  rw [evalBody s.hr];grind
end E612.Reef
