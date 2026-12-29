import JuniperFinal
namespace E612.Pine
open Large Quoin Cedar Juniper
open HalfCore (total)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt} {W : Cost} {M : Mark}

structure Pair (r t a : Int) (X Y : Pt) (b : Int) : Prop where
  fst : Triple r t a X Y.a
  snd : Triple r t X.a Y b
  low : X.k≤r
  high : r<Y.k
  one : Large.tax r X Y≤slack X
  two : 0≤rest r X Y
  edge : Y.k=2*r → b≤rest r X Y

def rise (r t : Int) (W : Cost) (a : Int) (X Y : Pt) (b : Int) :=
  W a X.a-W Y.a b-X.a-Y.a+2*(t*r)
abbrev Box := Pt → Int → Int → Int → Prop
variable {D : Box}

def holds (D : Box) (A : Pt) (x R k : Int) :=
  ∃ R' k', D A x R' k' ∧ R≤R' ∧ k≤k'

structure Rule (r t h : Int) (W : Cost) (D : Box) : Prop where
  base : fence r t W
  cap : ∀ A x R k, D A x R k → r<A.k ∧ 0<k ∧ k≤h
  one : ∀ a X b, Triple r t a X b → X.k≤r → gain r t W a X.a b≤0
  first : ∀ a X Y b, Pair r t a X Y b → 0<rise r t W a X Y b →
    holds D Y b (rest r X Y) (rise r t W a X Y b)
  stop : ∀ A x R k, D A x R k → ∀ X b, X.a=x → Triple r t A.a X b → X.k≤r →
    Large.tax r A X≤R → Large.tax r X A≤slack X → k+gain r t W A.a x b≤0
  step : ∀ A x R k, D A x R k → ∀ X Y b, X.a=x → Pair r t A.a X Y b →
    Large.tax r A X≤R → Large.tax r X A+Large.tax r X Y≤slack X →
    0<k+rise r t W A.a X Y b → holds D Y b (rest r X Y) (k+rise r t W A.a X Y b)

def can (r : Int) (D : Box) (A X : Pt) (k : Int) :=
  k=0 ∨ ∃ R, D A X.a R k ∧ Large.tax r A X≤R

structure Best (r : Int) (D : Box) (M : Mark) : Prop where
  mem : ∀ A X, can r D A X (M A X)
  top : ∀ A X k, can r D A X k → k≤M A X

theorem best (z : 0≤h) (T : Rule r t h W D) : ∃ M, Best r D M := by
  have f (A X : Pt) : ∃ i, can r D A X (-i) ∧ ∀ j, can r D A X (-j) → i≤j := by
    apply minInt (p:=fun i=>can r D A X (-i)) (b:= -h) (c:=0) _ (.inl (by omega))
    intro i e
    rcases e with u|⟨R,w,_⟩
    · omega
    have :=T.cap _ _ _ _ w;omega
  refine ⟨fun A X=> -Classical.choose (f A X),
    fun A X=>(Classical.choose_spec (f A X)).1,?_⟩
  intro A X k j
  have :=(Classical.choose_spec (f A X)).2 (-k) (by simpa using j)
  omega

theorem bestBand (z : 0≤h) (T : Rule r t h W D) (f : Best r D M) (A X : Pt) :
    0≤M A X ∧ M A X≤h ∧ (A.k≤r → M A X=0) := by
  rcases f.mem A X with j|⟨R,w,_⟩
  · omega
  have :=T.cap _ _ _ _ w;omega

theorem accepted (f : Best r D M) (e : holds D A X.a R k) (p : Large.tax r A X≤R) :
    k≤M A X := by
  obtain ⟨i,j,u,v,g⟩:=e
  have :=f.top A X j (.inr ⟨i,u,by omega⟩)
  omega

theorem coverLow (H : Range r t) (z : 0≤h) (T : Rule r t h W D) (f : Best r D M)
    (p : Y.k≤r) (a : Good r t X) (b : Good r t B)
    (w : Check r t X Y Z) (e : Check r t Y Z B) :
    M X Y+gain r t W X.a Y.a Z.a≤0 ∧
    (r<Z.k → M X Y+gain r t W X.a Y.a Z.a+gain r t W Y.a Z.a B.a≤M Z B) := by
  have l:=place H w a e.1
  have s:=place H e w.1 b
  have l1 : Triple r t X.a Y Z.a:=⟨l.good,l.lw,l.rw,l.rule⟩
  have l2 : Triple r t Y.a Z B.a:=⟨s.good,s.lw,s.rw,s.rule⟩
  have h1:=l.budget;have h2:=s.budget;have h3:=l.endpos;have h4:=s.endpos
  have h5:=l.pos
  constructor
  · rcases f.mem X Y with j|⟨R,u,g⟩
    · have :=T.one _ _ _ l1 p;omega
    exact T.stop _ _ _ _ u Y _ rfl l1 p g (by omega)
  intro q
  have u : Large.tax r Z B≤rest r Y Z := by unfold rest;omega
  have v1 : Pair r t X.a Y Z B.a :=
    ⟨l1,l2,p,q,by omega,by omega,by intro g;have :=s.edgeR g;omega⟩
  have e1 : gain r t W X.a Y.a Z.a+gain r t W Y.a Z.a B.a=rise r t W X.a Y Z B.a := by
    unfold rise gain;omega
  rw [Int.add_assoc,e1]
  by_cases j : 0<M X Y+rise r t W X.a Y Z B.a
  · rcases f.mem X Y with i|⟨R,y,g⟩
    · rw [i,Int.zero_add]
      exact accepted f (T.first _ _ _ _ v1 (by omega)) u
    exact accepted f (T.step _ _ _ _ y Y Z _ rfl v1 g h1 j) u
  have :=bestBand z T f Z B;omega
end E612.Pine
