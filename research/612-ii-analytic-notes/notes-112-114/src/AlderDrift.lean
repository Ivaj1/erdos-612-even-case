import AlderMass
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

structure Grid (r t : Int) (a u v : Seq) : Prop where
  hr : 2≤r
  ht : 1≤t
  tr : t≤r
  bound : ∀ i, a i≤126*r
  hu : ∀ i, 0<u i
  triple : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1)
  raw : ∀ i, v i=a i-r*u i
  edge : ∀ i, u i=t → u (i+1)=t → a i+a (i+1)≤2*r*t

theorem step (s : Grid r t a u v) (i : Nat) :
    a (i+3)-a i=u (i+2)-u (i+1) := by
  have :=s.triple i;have b:=s.triple (i+1);simp only [Nat.add_assoc,Nat.reduceAdd] at b;omega

theorem walk (s : Grid r t a u v) (i m : Nat) :
    let D:=r*(a (i+3*m)-a i)
    let W:=r*(126*(m:Int))+total (norm v) i (3*m)
    (-W≤D ∧ D≤W) := by
  induction m generalizing i with
  | zero => simp [total]
  | succ m ih =>
    have g (j : Nat) : 0≤r*u j ∧ r*u j≤126*r+norm v j := by
      have :=s.bound j;have :=s.raw j;have :=pos v j
      exact ⟨Int.mul_nonneg (by have :=s.hr;omega) (by have :=s.hu j;omega),by omega⟩
    have z:=ih (i+3)
    have h:=congrArg (r*·) (step s i)
    have x:=g (i+1);have y:=g (i+2);have p:=pos v i
    show - (r*(126*((m+1:Nat):Int))+total (norm v) i (3*(m+1))) ≤ _ ∧ _
    rw [show 3*(m+1)=3+3*m by omega,join]
    simp only [total,Int.add_zero,Int.natCast_succ,Int.mul_sub,
      Int.mul_add,Int.mul_one] at h z ⊢
    rw [show i+(3+3*m)=i+3+3*m by omega]
    rw [show i+1+1=i+2 by omega,Int.mul_comm r 126]
    have :=(pos v (i+1)).1;have :=(pos v (i+2)).1;omega

theorem near (s : Grid r t a u v) (l : 256*(k:Int)≤r) (d : m≤k)
    (z : 16*norm v i<(k:Int))
    (w : 256*total (norm v) i (3*m)<(k:Int)*k) :
    -(2*norm v (i+3*m))≤r*u (i+3*m)-r*u i ∧
    r*u (i+3*m)-r*u i≤2*norm v (i+3*m) := by
  have e:=walk s i m
  have h:=s.hr
  have p:=Int.mul_le_mul_of_nonneg_right l (show 0≤(k:Int) by omega)
  have q:=Int.mul_le_mul_of_nonneg_left (show 126*(m:Int)+norm v i+ (k:Int)≤128*(k:Int) by omega)
    (show 0≤r by omega)
  have z0:=pos v i;have z1:=pos v (i+3*m)
  have q0:=congrArg (r*·) (s.raw i)
  have rr:=Int.mul_le_mul_of_nonneg_left l (show 0≤r by omega)
  have e1:=Int.mul_le_mul_of_nonneg_left z0.2.1 (show 0≤r by omega)
  have e2:=Int.mul_le_mul_of_nonneg_left z0.2.2 (show 0≤r by omega)
  have f : 2*(a (i+3*m)-r*u i)≤r ∧ -r≤2*(a (i+3*m)-r*u i) := by
    have f1 : r*(2*(a (i+3*m)-r*u i))≤r*r ∧ r*(-r)≤r*(2*(a (i+3*m)-r*u i)) := by
      have p' : 256*((k:Int)*k)≤r*k := by grind
      have g : r*(128*(k:Int))*2≤r*r := by grind
      constructor <;> grind
    exact ⟨Int.le_of_mul_le_mul_left f1.1 (by omega),Int.le_of_mul_le_mul_left f1.2 (by omega)⟩
  have e3:=s.raw (i+3*m)
  by_cases b : u (i+3*m)<u i
  · have :=Int.mul_le_mul_of_nonneg_left (show u (i+3*m)+1≤u i by omega) (show 0≤r by omega)
    rw [Int.mul_add,Int.mul_one] at this;omega
  by_cases c : u i<u (i+3*m)
  · have :=Int.mul_le_mul_of_nonneg_left (show u i+1≤u (i+3*m) by omega) (show 0≤r by omega)
    rw [Int.mul_add,Int.mul_one] at this;omega
  rw [show u (i+3*m)=u i by omega];omega
end E612.Alder
