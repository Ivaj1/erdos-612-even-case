import JuniperHalf
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
variable {N : Threshold}
abbrev Mark := Pt → Pt → Int

def ok (r t h : Int) (N : Threshold) (X Y : Pt) (k : Int) :=
  k=0 ∨ 0<k ∧ k≤h ∧ r<X.k ∧ N X.a Y.a k≤load r t X Y.a (Large.tax r X Y)

structure Highest (r t h : Int) (N : Threshold) (M : Mark) : Prop where
  hit : ∀ X Y, ok r t h N X Y (M X Y)
  top : ∀ X Y k, ok r t h N X Y k → k≤M X Y

theorem tag (z : 0≤h) (r t : Int) (N : Threshold) :
    ∃ M, Highest r t h N M := by
  have v (X Y : Pt) : ∃ i, ok r t h N X Y (-i) ∧ ∀ j, ok r t h N X Y (-j) → i≤j :=
    minInt (p:=fun i=>ok r t h N X Y (-i)) (b:= -h) (c:=0)
      (by intro i p;unfold ok at p;omega) (.inl (by omega))
  refine ⟨fun X Y=> -Classical.choose (v X Y),
    fun X Y=>(Classical.choose_spec (v X Y)).1,?_⟩
  intro X Y k g
  have :=(Classical.choose_spec (v X Y)).2 (-k) (by simpa using g)
  omega

variable {M : Mark}
theorem tagBounds (l : Highest r t h N M) (z : 0≤h) (X Y : Pt) :
    0≤M X Y ∧ M X Y≤h := by have :=l.hit X Y;unfold ok at *;omega

theorem tagZero (l : Highest r t h N M) (v : X.k≤r) (Y : Pt) :
    M X Y=0 := by have :=l.hit X Y;unfold ok at *;omega

theorem spend (H : Range r t) (q : Slim r t) (l : Highest r t h N M) (a : Good r t A)
    (v : Check r t A X Y) (w : Check r t X Y Z) (u : Good r t Z) :
    useL r t N X.a Y (M X Y) ≤ Large.tax r Y X := by
  have c:=place H v a w.1
  have g:=place H w v.1 u
  unfold useL;split
  · exact g.pos
  rename_i m
  have e:=(compatible q c.rhs g.lhs).mpr ⟨Int.le_refl _,Int.le_refl _⟩
  have b:=(l.hit X Y).resolve_left m
  exact (needIff g.good g.lw g.pos g.lhs.cap).mpr ⟨g.edgeL,by omega⟩

theorem cheaper (g : Good r t X) (v : i≤j) : load r t X a j≤load r t X a i := by
  have :=debris g;have :=g.2.1;have :=g.1
  unfold load value Cedar.shift
  repeat' first | split | omega

theorem payLow (H : Range r t) (q : Slim r t) (T : Half r t h W N) (z : 0≤h)
    (l : Highest r t h N M) (p : Y.k≤r) (a : Good r t A) (b : Good r t B)
    (v : Check r t A X Y) (w : Check r t X Y Z) (e : Check r t Y Z B) :
    M X Y+gain r t W X.a Y.a Z.a≤0 ∧
    (r<Z.k → M X Y+gain r t W X.a Y.a Z.a+gain r t W Y.a Z.a B.a≤M Z B) := by
  have i:=spend H q l a v w e.1
  have f:=place H w v.1 e.1;have g:=place H e w.1 b
  have t1 : Triple r t X.a Y Z.a:=⟨f.good,f.lw,f.rw,f.rule⟩
  have t2 : Triple r t Y.a Z B.a:=⟨g.good,g.lw,g.rw,g.rule⟩
  have h1:=f.budget;have h2:=g.budget;have h3:=f.endpos;have h4:=g.endpos
  obtain ⟨p1,p2⟩:=tagBounds l z X Y
  refine ⟨T.low _ _ _ _ t1 p p1 p2 (by omega),?_⟩
  intro x
  have h5 : Large.tax r Z B≤rest r Y Z := by unfold rest;omega
  have h6:=T.pair _ _ _ _ _ t1 t2 p x p1 p2 (by omega) (by omega)
    (by intro r1;have :=g.edgeR r1;omega)
  dsimp only at h6
  by_cases m : 0<M X Y+gain r t W X.a Y.a Z.a+gain r t W Y.a Z.a B.a
  · have :=cheaper (X:=Z) (a:=B.a) (r:=r) (t:=t) g.good h5
    have :=h6 m
    exact l.top Z B _ (.inr ⟨m,this.1,x,by omega⟩)
  have :=tagBounds l z Z B;omega

end E612.Juniper
