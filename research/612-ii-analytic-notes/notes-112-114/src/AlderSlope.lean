import AlderDrift
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

theorem linear (s : Grid r t a u v) (l : 256*(k:Int)≤r) (d : m≤k)
    (z : 16*total (norm v) i 3<(k:Int))
    (w : 256*total (norm v) i (3*k+3)<(k:Int)*k) :
    let D:=r*(a (i+3*m)-a i)-r*((m:Int)*(u (i+2)-u (i+1)))
    let W:=2*total (norm v) i (3*m)
    (-W≤D ∧ D≤W) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have e:=ih (by omega)
    have est (j : Nat) (lo : i≤j) (hi : j≤i+2) :
        -(2*norm v (j+3*m))≤r*u (j+3*m)-r*u j ∧
        r*u (j+3*m)-r*u j≤2*norm v (j+3*m) := by
      have a0:=unit v lo (show j<i+3 by omega)
      have a1:=part v lo (show j+3*m≤i+(3*k+3) by omega)
      exact near s l (by omega) (by omega) (by omega)
    have e1:=est (i+1) (by omega) (by omega)
    have e2:=est (i+2) (by omega) (by omega)
    have f:=congrArg (r*·) (step s (i+3*m))
    have y:=pos v (i+3*m)
    rw [show i+1+3*m=i+3*m+1 by omega] at e1
    rw [show i+2+3*m=i+3*m+2 by omega] at e2
    rw [show 3*(m+1)=3*m+3 by omega,show i+(3*m+3)=i+3*m+3 by omega,join]
    simp only [total,Int.add_zero,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.mul_add,
      Int.mul_sub,Nat.add_assoc,Nat.reduceAdd] at e e1 e2 f y ⊢
    omega

theorem flat (s : Grid r t a u v) (l : 256*(k:Int)≤r) (b : 0<k)
    (z : 16*total (norm v) i 3<(k:Int)) (f : 16*norm v (i+3*k)<(k:Int))
    (w : 256*total (norm v) i (3*k+3)<(k:Int)*k) :
    u (i+1)=u (i+2) := by
  have e:=linear s l (m:=k) (by omega) z w
  have a0:=unit v (show i≤i by omega) (show i<i+3 by omega)
  have n:=near s (i:=i) l (m:=k) (show k≤k by omega) (by omega)
    (by have :=part v (show i≤i by omega) (show i+3*k≤i+(3*k+3) by omega);omega)
  have g:=part v (show i≤i by omega) (show i+3*k≤i+(3*k+3) by omega)
  have p:=pos v i;have q:=pos v (i+3*k)
  have x:=s.raw i;have y:=s.raw (i+3*k)
  have h:=s.hr
  have h1:=Int.mul_le_mul_of_nonneg_left l (show 0≤(k:Int) by omega)
  have h2:=Int.mul_le_mul_of_nonneg_left (show 4*(a (i+3*k)-a i)≤(k:Int) by omega) (show 0≤r by omega)
  have h3:=Int.mul_le_mul_of_nonneg_left (show -(k:Int)≤4*(a (i+3*k)-a i) by omega) (show 0≤r by omega)
  have H : 256*((k:Int)*k)≤r*k :=by grind
  by_cases c : u (i+2)<u (i+1)
  · have :=Int.mul_le_mul_of_nonneg_left (show u (i+2)-u (i+1)≤ -1 by omega)
      (show 0≤r*(k:Int) from Int.mul_nonneg (by omega) (by omega))
    grind
  by_cases c' : u (i+1)<u (i+2)
  · have :=Int.mul_le_mul_of_nonneg_left (show 1≤u (i+2)-u (i+1) by omega)
      (show 0≤r*(k:Int) from Int.mul_nonneg (by omega) (by omega))
    grind
  omega
end E612.Alder
