import AshEither
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem other (x : Good r t Z) (g : Check r t X Y Z)
    (e : Z.a<X.a) (v : Y.k+Z.k≤2*r) (s : Y.a<Y.k*(Y.u-(X.a-Z.a))) :
    fits r t Y Z := by
  let u:=Y.u-(X.a-Z.a)
  have k0:=g.1.2.2.2.1
  have u0 : 1≤u := by
    by_cases f : u≤0
    · have :=Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤Y.k by omega) f
      have :=g.1.1
      change Y.a<Y.k*u at s
      omega
    omega
  let V : Pt:=⟨Y.a,u,Y.k⟩
  have ok : Good r t V := by
    have p:=Int.mul_le_mul_of_nonneg_left (show u≤Y.u by unfold u;omega) (show 0≤Y.k-1 by omega)
    have h:=g.1.2.2.2.2.2.1
    change Y.a<Y.k*u at s
    exact ⟨g.1.1,g.1.2.1,u0,k0,g.1.2.2.2.2.1,show (Y.k-1)*u<Y.a by omega,Int.le_of_lt s⟩
  have o : V.k+Z.k≤2*r:=v
  refine ⟨V,rfl,exactEdge ok x x o o ?_,?_⟩
  · have :=g.2.1
    simp only [V,u];omega
  rw [Good.zero ok (by omega)]
  exact Int.le_max_left _ _

theorem alternative (hr : 2≤r) (ht : t≤r)
    (x : Check r t A X Y) (y : Check r t X Y Z) (z : Check r t Y Z B) :
    fits r t Y X ∨ fits r t Y Z := by
  have f : Large.tax r X Y+X.a≤X.k*X.u := by have :=x.2.2; unfold Large.tax at *;omega
  have g : Large.tax r Z Y+Z.a≤Z.k*Z.u := by have :=z.2.2; unfold Large.tax at *;omega
  by_cases ex : fits r t Y X
  · exact .inl ex
  by_cases ez : fits r t Y Z
  · exact .inr ez
  by_cases a : Z.a<X.a
  · obtain ⟨c,d⟩:=forced hr ht x.1 z.1 y f g a ex
    exact .inr (other z.1 y a c d)
  by_cases b : X.a<Z.a
  · obtain ⟨c,d⟩:=forced hr ht z.1 x.1 y.rev g f b ez
    exact .inl (other x.1 y.rev b c d)
  have e:=y.2.2
  by_cases k : Large.tax r Y X≤Large.tax r Y Z
  · exact .inl (drop x.1 y f (by omega) (by rw [show X.a-Z.a=0 by omega,Int.add_zero];omega))
  exact .inr (drop z.1 y.rev g (by omega) (by rw [show Z.a-X.a=0 by omega,Int.add_zero];omega))
end E612.Ash
