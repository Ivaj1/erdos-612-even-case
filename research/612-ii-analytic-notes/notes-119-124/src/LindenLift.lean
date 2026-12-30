import LindenDozenClose
import LindenPairClose
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

open HalfCore

theorem dilatedMax (h : 0<k) (x : Int) : max 0 (k*x)=k*max 0 x := by
  by_cases a : 0≤x
  · have b:=Int.mul_nonneg (show 0≤k by omega) a
    rw [show max 0 x=x by omega];omega
  have b := Int.mul_nonneg (show 0≤k by omega) (show 0≤ -x by omega)
  rw [Int.mul_neg] at b
  rw [show max 0 x=0 by omega,Int.mul_zero];omega

theorem contact (h : 0<k) (m : Int) (a : Contact r x y z p q w m) :
    Contact r (k*x) (k*y) (k*z) (k*p) (k*q) (k*w) m := by
  obtain ⟨f,g,b,j⟩:=a
  have l:=Int.mul_lt_mul_of_pos_left f h
  have u:=Int.mul_le_mul_of_nonneg_left g (show 0≤k by omega)
  have e:=Int.mul_le_mul_of_nonneg_left j (show 0≤k by omega)
  unfold Contact
  rw [show k*x-(2*r-m)*(k*p)=k*(x-(2*r-m)*p) by grind,
    show k*z-(2*r-m)*(k*w)=k*(z-(2*r-m)*w) by grind,
    dilatedMax h,dilatedMax h]
  grind

theorem lengthSum (a : Seq) (n i : Nat) (k : Int) :
    total (fun j=>k*a j) i n=k*total a i n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Int.mul_add]

theorem dilate (f : Counter r t) (h : 0<k) : Counter r (k*t) := by
  obtain ⟨n,a,u,hn,pa,pu,ba,bu,eq,c,g⟩:=f
  refine ⟨n,(fun j=>k*a j),(fun j=>k*u j),hn,fun j=>congrArg (k*·) (pa j),
    fun j=>congrArg (k*·) (pu j),?_,?_,?_,?_,?_⟩
  · intro j
    have w:=Int.mul_pos h (show 0<a j by have :=(ba j).1;omega)
    have v:=Int.mul_le_mul_of_nonneg_left (ba j).2 (show 0≤k by omega)
    exact ⟨w,by grind⟩
  · intro j
    exact Int.mul_pos h (bu j)
  · intro j
    have v:=congrArg (k*·) (eq j)
    dsimp only at *
    grind
  · intro j
    obtain ⟨m,z⟩:=c j
    exact ⟨m,contact h m z⟩
  · rw [lengthSum]
    have w:=Int.mul_lt_mul_of_pos_left g h
    grind

theorem exactLift (f : Exact r t 1) (h : 0<k) : Exact r (k*t) k := by
  obtain ⟨n,a,u,hn,pa,pu,ba,bu,eq,c,g⟩:=f
  refine ⟨n,(fun j=>k*a j),(fun j=>k*u j),hn,fun j=>congrArg (k*·) (pa j),
    fun j=>congrArg (k*·) (pu j),?_,?_,?_,?_,?_⟩
  · intro j
    have w:=Int.mul_pos h (show 0<a j by have :=(ba j).1;omega)
    have v:=Int.mul_le_mul_of_nonneg_left (ba j).2 (show 0≤k by omega)
    exact ⟨w,by grind⟩
  · intro j
    exact Int.mul_pos h (bu j)
  · intro j
    have v:=congrArg (k*·) (eq j)
    dsimp only at *
    grind
  · intro j
    obtain ⟨m,z⟩:=c j
    exact ⟨m,contact h m z⟩
  · rw [lengthSum]
    rw [g]
    grind

theorem sharp (h : 0<k) :
    (57≤r → Exact r (k*12) k) ∧ (58≤r → Exact r (k*14) k) :=
  ⟨fun b=>exactLift (twelve b) h,fun b=>exactLift (fourteen b) h⟩

theorem negatives (h : 0<k) :
    (57≤r → Counter r (k*12)) ∧ (58≤r → Counter r (k*14)) :=
  ⟨fun b=>toCounter ((sharp h).1 b) h,fun b=>toCounter ((sharp h).2 b) h⟩
end E612.Linden
