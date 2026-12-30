import AshMirror
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem forced (hr : 2≤r) (ht : t≤r) (f : Good r t X) (l : Good r t Z) (g : Check r t X Y Z)
    (a : Large.tax r X Y+X.a≤X.k*X.u)
    (b : Large.tax r Z Y+Z.a≤Z.k*Z.u)
    (e : Z.a<X.a) (notX : ¬ fits r t Y X) :
    Y.k+Z.k≤2*r ∧ Y.a<Y.k*(Y.u-(X.a-Z.a)) := by
  have h : Y.k*(Y.u+(X.a-Z.a))<Y.a+2*Large.tax r Y X := by
    by_cases v : Y.a+2*Large.tax r Y X≤Y.k*(Y.u+(X.a-Z.a))
    · exact False.elim (notX (drop f g a (by omega) v))
    omega
  have k0:=count f g.1 a (by have :=g.2.2;unfold Large.tax at *;omega)
  have k1:=count l g.1 b (by have :=g.2.2;unfold Large.tax at *;omega)
  have l0:=Int.mul_le_mul_of_nonneg_right (show 1≤Y.k by exact g.1.2.2.2.1)
    (show 0≤X.a-Z.a by omega)
  rw [Int.one_mul] at l0
  rw [Int.mul_add] at h
  have t0:=g.2.2
  have x : 0≤Large.tax r Y Z := Int.le_max_left _ _
  have tx : 0<Large.tax r Y X:=by omega
  have ex : X.k=2*r-Y.k+1 := by
    by_cases p : X.k+Y.k≤2*r
    · rw [Good.zero f (by omega)] at tx;omega
    omega
  constructor
  · by_cases m : Y.k+Z.k≤2*r
    · exact m
    have ez : Z.k=X.k:=by omega
    have n : X.u<Z.u := by
      by_cases le : Z.u≤X.u
      · have sc:=Int.mul_le_mul_of_nonneg_left le (show 0≤2*r-Y.k by have :=g.1.2.2.2.2.1;omega)
        unfold Large.tax at h t0 tx x
        omega
      omega
    have cc : 0≤2*r-Y.k := by have :=g.1.2.2.2.2.1;omega
    have sc:=Int.mul_le_mul_of_nonneg_left (show X.u+1≤Z.u by omega) cc
    rw [Int.mul_add,Int.mul_one] at sc
    have z:=l.2.2.2.2.2.1
    have x1:=f.2.2.2.2.2.2
    rw [ez,ex,Int.add_sub_cancel] at z
    rw [ex,Int.add_mul,Int.one_mul] at x1
    have pc:=Int.mul_le_mul_of_nonneg_left (show 1≤X.a-Z.a by omega)
      (show 0≤Y.k by have :=g.1.2.2.2.1;omega)
    rw [Int.mul_one] at pc
    have yy:=g.1.2.2.2.2.2.1
    rw [Int.sub_mul,Int.one_mul] at yy
    have upper : r*(3*r-1)<(Y.k-1)*Y.u+2*((2*r-Y.k)*X.u) → False := by
      intro v
      have st:=Int.mul_le_mul_of_nonneg_right ht (show 0≤3*r-1 by omega)
      have d0:=g.2.1
      rw [Int.sub_mul,Int.one_mul] at v
      unfold Large.tax at h t0 tx
      omega
    have cap : max Y.k (2*r-Y.k)<X.u ∧ max Y.k (2*r-Y.k)<Y.u := by
      unfold Large.tax at h t0 tx
      omega
    have lb:=Int.mul_le_mul_of_nonneg_left (show max Y.k (2*r-Y.k)+1≤X.u by omega) cc
    have lc:=Int.mul_le_mul_of_nonneg_left (show max Y.k (2*r-Y.k)+1≤Y.u by omega)
      (show 0≤Y.k-1 by have :=g.1.2.2.2.1;omega)
    rw [Int.mul_add,Int.mul_one] at lb lc
    have zz : r*(3*r-1)≤(Y.k-1)*max Y.k (2*r-Y.k)+2*((2*r-Y.k)*max Y.k (2*r-Y.k)) := by
      rcases Int.le_total Y.k r with l|l
      · rw [Int.max_eq_right (by omega)]
        have :=Int.mul_nonneg (show 0≤r-Y.k by omega) (show 0≤5*r-Y.k-1 by omega)
        grind
      · rw [Int.max_eq_left (by omega)]
        have :=Int.mul_nonneg (show 0≤Y.k-r by omega) (show 0≤3*r-1-Y.k by omega)
        grind
    exact False.elim (upper (by omega))
  · rw [Int.mul_sub];omega
end E612.Ash
