import JuniperMove
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
variable {N : Threshold}

def useL (r t : Int) (N : Threshold) (a : Int) (X : Pt) (k : Int) :=
  if k=0 then 0 else need r t X a (limit r t-N a X.a k)

def rest (r : Int) (X Y : Pt) := slack Y-Large.tax r Y X

structure Half (r t h : Int) (W : Cost) (N : Threshold) : Prop where
  base : fence r t W
  low : ∀ a X b k, Triple r t a X b → X.k≤r → 0≤k → k≤h →
     useL r t N a X k≤slack X → k+gain r t W a X.a b≤0
  pair : ∀ a X Y b k, Triple r t a X Y.a → Triple r t X.a Y b → X.k≤r → r<Y.k →
     0≤k → k≤h → useL r t N a X k+Large.tax r X Y≤slack X →
     0≤rest r X Y → (Y.k=2*r → b≤rest r X Y) →
     let j:=k+gain r t W a X.a Y.a+gain r t W X.a Y.a b
     0<j → j≤h ∧ N Y.a b j≤load r t Y b (rest r X Y)

theorem push (H : Range r t) (G : Normal r t h W N)
    (f : Triple r t a X b) (l : X.k≤r) (p : 0≤k) (y : k≤h) (z : 0≤i)
    (s : useL r t N a X k+i≤slack X) :
    ∃ j, Tile r t a X b j i ∧ N a X.a k≤limit r t-load r t X a j := by
  have m:=H.hr
  by_cases e : k=0
  · subst k
    have g : Tile r t a X b 0 i :=
      ⟨f.good,f.lw,f.rw,f.rule,by decide,z,by simpa [useL] using s,by omega,by omega⟩
    have :=easy g.lhs l;have :=middle r t
    have :=G.base a X.a f.lw ⟨f.good.1,f.good.2.1⟩
    exact ⟨0,g,by omega⟩
  rw [useL,ite_eq_right e] at s
  have v:=nonneg (X:=X) (c:=limit r t-N a X.a k) f.lw
  have b1:=(needIff (c:=limit r t-N a X.a k) f.good f.lw v (by omega)).mp (Int.le_refl _)
  exact ⟨_,⟨f.good,f.lw,f.rw,f.rule,v,z,s,b1.1,by omega⟩,by omega⟩

theorem nextPay (H : Range r t) (G : Normal r t h W N)
    (f : Triple r t a X b) (l : X.k≤r) (p : 0≤k) (y : k≤h)
    (z : 0≤i) (s : useL r t N a X k+i≤slack X) :
    (∃ j, Tile r t a X b j i) ∧ k+gain r t W a X.a b≤0 ∧
    N X.a b (k+gain r t W a X.a b)≤load r t X b i := by
  obtain ⟨j,v,e⟩:=push H G f l p y z s
  have w:=localMove G.toTest v (by omega) y e
  refine ⟨⟨j,v⟩,?_,w⟩
  by_cases u : 1≤k+gain r t W a X.a b
  · have :=(G.base _ _ ⟨f.good.1,f.good.2.1⟩ f.rw).2
    have :=G.mono X.a b _ _ u;have :=easy v.rhs l;omega
  omega

theorem half (H : Range r t) (q : Slim r t) (G : Normal r t h W N) (e : fence r t W)
    (baseArc : fits r t W) (length : cover r t h) :
    Half r t h W N := by
  refine ⟨e,?_,?_⟩
  · intro a X b k f l p y s
    exact (nextPay H G f l p y (i:=0) (by decide) (by omega)).2.1
  intro a X Y b k f g l u p y s z d
  dsimp only
  intro m
  have v : 0≤Large.tax r X Y := by unfold Large.tax;omega
  obtain ⟨⟨j,c⟩,l1,l2⟩:=nextPay H G f l p y v s
  have w : Tile r t X.a Y b (Large.tax r Y X) (rest r X Y) := by
    refine ⟨g.good,g.lw,g.rw,g.rule,by unfold Large.tax;omega,z,by unfold rest;omega,?_,d⟩
    intro i;unfold Large.tax;rw [i,Int.sub_self,Int.zero_mul];omega
  have t0:=(compatible q c.rhs w.lhs).mpr ⟨Int.le_refl _,Int.le_refl _⟩
  by_cases b0 : -h≤k+gain r t W a X.a Y.a
  · have a0:=localMove G.toTest w b0 (by omega) (by omega)
    refine ⟨?_,a0⟩
    apply Int.le_of_not_gt;intro j1
    have :=G.stop Y.a b _ j1;have :=rangeLoad w.rhs;omega
  have :=length _ _ _ _ _ w u
  have :=debt H baseArc G.soft w u
  unfold gain at *
  omega

theorem compress (H : Range r t) (q : Slim r t) (g : cover r t h)
    (z : 0≤h) (u : ¬Counter r t) :
    ∃ W N, Half r t h W N ∧ Normal r t h W N := by
  obtain ⟨W,f,s,w⟩:=choose H u
  obtain ⟨P,l⟩:=extend H q u w f
  have b : Band r t h W (trim W P h) :=
    ⟨w,s,trimLaw H f s l g z,by intro a x n;unfold trim;omega⟩
  obtain ⟨N,v⟩:=normalize H b
  exact ⟨W,N,half H q v w f g,v⟩
end E612.Juniper
