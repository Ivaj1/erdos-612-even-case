import IvyPrice
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem surplus (k : Band r t Q M)
    (e : Pair (2*r-1) Q a b (M-x) (M-y) p q)
    (vx : 1≤v) (z0 : a+v-q=z) (hz : 0≤z) :
    rawPrice r t Q M c a x - rawPrice r t Q M c z y
      + (t-1)*lossAt (M-x) (M-y) + scale r Q*(Q-t)*(v-1)
    ≤ factor r Q*(q-t) := by
  have p0:=k.ht
  have s : phi z (M-y) - phi a (M-x) + lossAt (M-x) (M-y) ≤ scale r Q*(q-Q) :=
    transport e vx hz z0
  have :=Int.mul_le_mul_of_nonneg_left s (show 0≤t-1 by omega)
  unfold rawPrice factor
  rw [←z0] at *
  grind

theorem passage (k : Band r t Q M)
    (e : Pair (2*r-1) Q a b (M-x) (M-y) p q)
    (z0 : a+1-q≤z) :
    price r t Q M c a x-price r t Q M c z y≤q-t := by
  have h:=e.ax
  have v:=surplus (c:=c) k e (v:=max 0 z+q-a)
    (by omega) (z:=max 0 z) (by omega) (by omega)
  have ht:=k.ht;have t0:=k.hq
  have :=Int.mul_nonneg (show 0≤t-1 by omega) (ceilingLoss e).1
  have :=Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt (factors k).1)
      (show 0≤Q-t by omega)) (show 0≤max 0 z+q-a-1 by omega)
  unfold price
  rw [Int.max_eq_right (by omega : 0≤a)]
  exact floorBudget (factors k).2 (by omega)

def low (M : Int) (I : Node) := I.1.a≤M
def cost (r t Q M c : Int) (I : Node) :=
  price r t Q M c I.2.a I.1.a -
  price r t Q M c (t*(3*r-1)+1-I.1.a-I.2.a) I.1.a

theorem hinge (k : Band r t Q M)
    (j : link r t I.1 I.2 J.1 J.2) (x : low M I) :
    0≤cost r t Q M c I + cost r t Q M c J := by
  obtain ⟨P,a,b,w,_,_⟩:=j
  have :=w.1.2.2.1;have :=w.2.1
  have u : J.1.a=I.1.a:=by omega
  unfold low at x
  have :=increasing (c:=c) k x
    (show t*(3*r-1)+1-I.1.a-I.2.a≤J.2.a by omega)
  have :=increasing (c:=c) k x
    (show t*(3*r-1)+1-I.1.a-J.2.a≤I.2.a by omega)
  unfold cost;rw [u];omega

theorem safeCost (k : Band r t Q M) (w : safe r t I) (x : low M I) :
    0≤cost r t Q M c I := by
  obtain ⟨P,a,h,g⟩:=w.2
  have :=h.1.2.2.1; have :=h.2.1
  have :=increasing (c:=c) k (show I.1.a≤M from x)
    (show t*(3*r-1)+1-I.1.a-I.2.a≤I.2.a by omega)
  unfold cost;omega
end E612.Ivy
