import AshClosure
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem pair (a : Check r t A X Y) (b : Check r t X Y B) :
    X.a*Y.u+Y.a*X.u≤2*r*X.u*Y.u := by
  rcases Int.le_total X.u Y.u with h|h
  · exact pairSmall (a.1.2.2.1) h a.1.2.2.2.2.2.2
      (by have :=a.2.2;unfold Large.tax at *;omega)
  have :=pairSmall (r:=r) (y:=X.a) (b.1.2.2.1) h b.1.2.2.2.2.2.2
      (by have :=b.2.2;unfold Large.tax at *;omega)
  grind

theorem rim (a : Check r t A X Y) (p : fits r t A X) :
    X.u*(t*(3*r-1))≤X.u*(Y.a+(2*r-1)*X.u)+(2*r*X.u-X.a)*(X.a-Y.a) := by
  obtain ⟨V,e,k,u⟩:=p
  have b:=pair k (leCheck a e u)
  have f : V.u=X.u+(X.a-Y.a) := by have :=k.2.1;have :=a.2.1;omega
  have l : V.a=t*(3*r-1)+X.u-X.a-Y.a:=by have :=a.2.1;omega
  rw [l,f] at b
  grind

theorem sq (x : Int) : 0≤x*x := by
  rcases Int.le_total 0 x with u|u
  · exact Int.mul_nonneg u u
  have :=Int.mul_nonneg (show 0≤-x by omega) (show 0≤-x by omega)
  grind
theorem mean (hr : 2≤r) (hp : 1≤p) (hq : 1≤q)
    (h : x*q+y*p≤2*r*p*q) (e : y≤x) : 2*y≤r*(p+q) := by
  have a:=Int.mul_le_mul_of_nonneg_right e (show 0≤q by omega)
  have b:=Int.mul_nonneg (show 0≤r by omega) (sq (p-q))
  have c : 2*y*(p+q)≤r*(p+q)*(p+q) := by grind
  by_cases g : 2*y≤r*(p+q)
  · exact g
  have :=Int.mul_lt_mul_of_pos_right (show r*(p+q)<2*y by omega) (show 0<p+q by omega)
  omega

theorem same (hx : 1≤x) (hr : 2≤r) (hp : 1≤p) (hq : 1≤q)
    (h : x*q+y*p≤2*r*p*q) (e : y≤x) (u : q≤p)
    (b : q*d≤q*(x+(2*r-1)*q)+(2*r*q-y)*(y-x)) :
    2*d≤(3*r-1)*(p+q) := by
  have m:=mean hr hp hq h e
  have a:=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤p-q by omega)
  have w : 0≤2*r*q-y := by
    have :=Int.mul_nonneg (show 0≤x by omega) (show 0≤q by omega)
    by_cases v : 2*r*q-y<0
    · have :=Int.mul_neg_of_neg_of_pos v (show 0<p by omega)
      grind
    omega
  by_cases i : p≤x
  · have j : q≤2*r*q-y := by
      have :=Int.mul_le_mul_of_nonneg_right i (show 0≤q by omega)
      by_cases z : 2*r*q-y<q
      · have :=Int.mul_lt_mul_of_pos_right z (show 0<p by omega)
        grind
      omega
    have :=Int.mul_le_mul_of_nonneg_right j (show 0≤x-y by omega)
    have z : d≤y+(2*r-1)*q := by
      by_cases k : y+(2*r-1)*q<d
      · have :=Int.mul_lt_mul_of_pos_left k (show 0<q by omega)
        grind
      omega
    grind
  have :=Int.mul_nonneg w (show 0≤x-y by omega)
  have z : d≤x+(2*r-1)*q := by
    by_cases k : x+(2*r-1)*q<d
    · have :=Int.mul_lt_mul_of_pos_left k (show 0<q by omega)
      grind
    omega
  have :=Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤p by omega)
  have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤q by omega)
  grind
end E612.Ash
