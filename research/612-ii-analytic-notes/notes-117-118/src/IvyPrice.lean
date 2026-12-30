import IvyAcross
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

structure Band (r t Q M : Int) : Prop where
  hr : 2≤r
  ht : 1≤t
  hq : t≤Q
  big : 2≤Q
  top : 1≤M
  bound : M≤2*r
  ident : t*(3*r-1)=(2*r-1)*Q+M

theorem nine (u : 5≤r) : Band r 9 13 (r+4) :=
  ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem ten (u : 3≤r) : Band r 10 15 5 :=
  ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem floorBudget (u : 0<d) (e : a-b≤d*c) : a/d-b/d≤c := by
  have f:=Int.emod_nonneg a (show d≠0 by omega)
  have g:=Int.emod_lt_of_pos b u
  have :=Int.emod_add_mul_ediv a d
  have :=Int.emod_add_mul_ediv b d
  by_cases h : c+1≤a/d-b/d
  · have :=Int.mul_le_mul_of_nonneg_left h (show 0≤d by omega)
    grind
  omega

def scale (r Q : Int) := 2*coeff (2*r-1) Q
def factor (r Q : Int) := scale r Q*(Q-1)
def rawPrice (r t Q M c a x : Int) :=
    scale r Q*((Q-t)*a+c) - (t-1)*phi a (M-x)
def price (r t Q M c a x : Int) :=
    rawPrice r t Q M c (max 0 a) x / factor r Q

theorem factors (u : Band r t Q M) :
    0<scale r Q ∧ 0<factor r Q := by
  have l:=u.hr;have q:=u.big
  have p : 0<scale r Q := Int.mul_pos (by decide)
    (Int.mul_pos (by omega) (by omega))
  exact ⟨p,Int.mul_pos p (by omega)⟩

theorem increasing (u : Band r t Q M) (x0 : x≤M) (ab : a≤b) :
    price r t Q M c a x ≤ price r t Q M c b x := by
  have ht:=u.ht;have hq:=u.hq
  have e : max 0 a ≤ max 0 b := by omega
  have m:=antiA (show 0≤M-x by omega) (show 0≤max 0 a by omega) e
  have :=Int.mul_le_mul_of_nonneg_left m (show 0≤t-1 by omega)
  have k:=Int.mul_le_mul_of_nonneg_left e (show 0≤Q-t by omega)
  have :=Int.mul_le_mul_of_nonneg_left
    (show (Q-t)*max 0 a+c≤(Q-t)*max 0 b+c by omega)
    (Int.le_of_lt (factors u).1)
  have z : rawPrice r t Q M c (max 0 a) x - rawPrice r t Q M c (max 0 b) x≤factor r Q*0 :=
    by unfold rawPrice;rw [Int.mul_zero];omega
  have :=floorBudget (factors u).2 z
  unfold price;omega
end E612.Ivy
