import QuoinArc
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def fits (r t : Int) (Y X : Pt) :=
  ∃ V : Pt, V.a=Y.a ∧ Check r t X V X ∧ Large.tax r X V≤Large.tax r X Y

theorem count (a : Good r t X) (b : Good r t Y)
    (u : Large.tax r X Y + X.a≤X.k*X.u)
    (v : Large.tax r Y X + Y.a≤Y.k*Y.u) :
    X.k+Y.k≤2*r+1 := by
  by_cases e : X.k+Y.k≥2*r+2
  · have p:=Int.mul_le_mul_of_nonneg_right (show 2*r-X.k≤Y.k-2 by omega)
        (show 0≤Y.u by have :=b.2.2.1;omega)
    have q:=Int.mul_le_mul_of_nonneg_right (show 2*r-Y.k≤X.k-2 by omega)
        (show 0≤X.u by have :=a.2.2.1;omega)
    have x:=a.2.2.2.2.2.1
    have y:=b.2.2.2.2.2.1
    simp only [Int.sub_mul,Int.one_mul,Int.two_mul,Large.tax] at u v x y p q
    omega
  omega

theorem drop (f : Good r t X) (g : Check r t X Y Z)
    (a : Large.tax r X Y+X.a≤X.k*X.u)
    (e : Z.a≤X.a)
    (enough : Y.a+2*Large.tax r Y X≤Y.k*(Y.u+(X.a-Z.a))) :
    fits r t Y X := by
  have y:=g.1
  let u:=Y.u+(X.a-Z.a)
  have k : 1≤u := by unfold u;have :=y.2.2.1;omega
  have le : num Y.a u≤Y.k := by
    have h:=(ceil_spec y.1 k).2.1
    by_cases c : Y.k<num Y.a u
    · have l:=Int.mul_le_mul_of_nonneg_right (show Y.k≤num Y.a u-1 by omega) (show 0≤u by omega)
      have :=Int.mul_le_mul_of_nonneg_left (show Y.u≤u by unfold u;omega)
        (show 0≤Y.k by have :=y.2.2.2.1;omega)
      have :=y.2.2.2.2.2.2
      omega
    omega
  let V : Pt:=⟨Y.a,u,num Y.a u⟩
  have b : Good r t V := basic y.1 k y.2.1 (by have :=y.2.2.2.2.1;omega)
  have eq : X.a+V.a+X.a=t*(3*r-1)+V.u := by
    have :=g.2.1;unfold V u;dsimp;omega
  have k0:=count f y a (by have :=g.2.2;unfold Large.tax at *;omega)
  refine ⟨V,rfl,?_,?_⟩
  · by_cases m : num Y.a u=Y.k
    · refine ⟨b,eq,?_⟩
      simp only [V,m]
      change Y.a + Large.tax r ⟨Y.a,u,Y.k⟩ X + Large.tax r ⟨Y.a,u,Y.k⟩ X ≤ Y.k*u
      change Y.a+Large.tax r Y X+Large.tax r Y X≤Y.k*(Y.u+(X.a-Z.a))
      rw [Int.two_mul,←Int.add_assoc] at enough;exact enough
    · exact exactEdge b f f (by simp only [V];omega) (by simp only [V];omega) eq
  · have :=Int.mul_le_mul_of_nonneg_left (show Y.u≤u by unfold u;omega)
      (show 0≤2*r-X.k by have :=f.2.2.2.2.1;omega)
    simp only [Large.tax,V];omega
end E612.Ash
