import LaneJoin
namespace E612.Marsh
open Large
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}

theorem near (e : 1≤L) (a : Int) :
    ∃ b j : Int, a+j=L*b ∧ -L≤2*j ∧ 2*j≤L := by
  let b := (2*a+L)/(2*L)
  let j := L*b-a
  have v := Int.emod_add_mul_ediv (2*a+L) (2*L)
  have t := Int.emod_nonneg (2*a+L) (show 2*L≠0 by omega)
  have u := Int.emod_lt_of_pos (2*a+L) (show 0<2*L by omega)
  refine ⟨b,j,?_,?_,?_⟩ <;> unfold j b <;> grind

theorem rounding (e : 1≤L) (a b : Int) :
    ∃ z j k : Int, L*L*z=L*a+b+L*j+k ∧ -L≤2*j ∧ 2*j≤L ∧ -L≤2*k ∧ 2*k≤L := by
  obtain ⟨h,k,d,u,v⟩:=near e b
  obtain ⟨z,j,f,l,m⟩:=near e (a+h)
  have :=congrArg (fun x=>L*x) f
  exact ⟨z,j,k,by grind,l,m,u,v⟩

theorem radius (e : -L≤2*j) (f : 2*j≤L) (x : Int) :
    -L*(x.natAbs : Int)≤2*j*x := by
  by_cases t : 0≤x
  · have :=Int.mul_le_mul_of_nonneg_right e t
    have : (x.natAbs:Int)=x := by omega
    rw [this];assumption
  have :=Int.mul_le_mul_of_nonpos_right f (show x≤0 by omega)
  have : (x.natAbs:Int)= -x := by omega
  rw [this];grind

theorem constant (h : 360≤r) (z : 0≤b)
    (w : 0≤2*a-L*C) (j : -L*C≤2*k) (g : M=a+(r-360)*b+k) : 0≤M := by
  have :=Int.mul_nonneg (show 0≤r-360 by omega) z
  grind

theorem interval (h : 0≤s) (f : s≤k) (e : 0<k)
    (d : 0≤a) (l : 0≤2*a+k*b) (m : 0≤a+k*b+k*k*C) :
    0≤a+s*b+s*s*C := by
  have n : 0≤k-s := by omega
  have g := Int.mul_nonneg (Int.mul_nonneg n n) d
  have u := Int.mul_nonneg (Int.mul_nonneg h n) l
  have v := Int.mul_nonneg (Int.mul_nonneg h h) m
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos e e);grind

theorem blend (li : 0≤i) (hi : i≤n) (u : 0≤x) (v : 0≤x+n*y) :
    0≤x+i*y := by
  by_cases t : 0≤y
  · have :=Int.mul_nonneg li t;omega
  have :=Int.mul_le_mul_of_nonpos_right hi (show y≤0 by omega)
  omega

theorem bridgeEven (t0 : t=2*a) (v : P=3*a) (h : 2≤P)
    (f : L=t*(3*r-1)+1-3*a-2*D)
    (g : H=a+(a*L)%(P-1)) (w : k=3*((a*L)/(P-1))-L) :
    a≤H ∧ H≤a+P-2 ∧ 2*(D+H)+(P-1)*k=t*(3*r-1)+1-H := by
  have b:=Int.emod_add_mul_ediv (a*L) (P-1)
  have t:=Int.emod_nonneg (a*L) (show P-1≠0 by omega)
  have u:=Int.emod_lt_of_pos (a*L) (show 0<P-1 by omega)
  grind

theorem bridgeOdd (h : 2≤P) (f : L=t*(3*r-1)-2*B)
    (g : H=1+L%(P-1)) (w : k=L/(P-1)+2*H)
    (v : D=B-P*H) :
    1≤H ∧ H≤P-1 ∧ 2*(D+H)+(P-1)*k=t*(3*r-1)+1-H := by
  have b:=Int.emod_add_mul_ediv L (P-1)
  have t:=Int.emod_nonneg L (show P-1≠0 by omega)
  have u:=Int.emod_lt_of_pos L (show 0<P-1 by omega)
  grind

theorem bridgeEleven (e : D=3*j+1) (v : H=11*r-4-2*j) :
    2*(D+H)=11*(3*r-1)+1-H := by omega
end E612.Marsh
