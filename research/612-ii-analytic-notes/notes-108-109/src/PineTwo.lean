import PineFace
namespace E612.Pine
open Large Quoin Cedar Juniper
open HalfCore (total)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt} {W : Cost} {M : Mark}

variable {D D' : Box}

def issue (r t : Int) (W : Cost) : Box :=
  fun Y b R k => ∃ a X, Pair r t a X Y b ∧ R=rest r X Y ∧ k=rise r t W a X Y b ∧ 0<k

def send (r t : Int) (W : Cost) (D : Box) : Box :=
  fun Y b R k => ∃ A X R₀ k₀, D A X.a R₀ k₀ ∧ Pair r t A.a X Y b ∧
    Large.tax r A X≤R₀ ∧ Large.tax r X A+Large.tax r X Y≤slack X ∧
    R=rest r X Y ∧ k=k₀+rise r t W A.a X Y b ∧ 0<k

def accept (r t h : Int) (W : Cost) (D : Box) :=
  ∀ A x R k, D A x R k → r<A.k ∧ 0<k ∧ k≤h ∧
    ∀ X b, X.a=x → Triple r t A.a X b → X.k≤r →
    Large.tax r A X≤R → Large.tax r X A≤slack X → k+gain r t W A.a x b≤0

def includes (D D' : Box) :=
  ∀ A x R k, D A x R k → holds D' A x R k

theorem leads (e : includes D D') :
    includes (send r t W D) (send r t W D') := by
  rintro Y b R k ⟨A,X,R₀,k₀,u,g,v,w,rfl,rfl,h⟩
  obtain ⟨i,j,m,l,n⟩:=e _ _ _ _ u
  exact ⟨_,j+rise r t W A.a X Y b,⟨A,X,i,j,m,g,by omega,w,rfl,rfl,by omega⟩,Int.le_refl _,by omega⟩

theorem less (e : includes D D') (k : accept r t h W D') : accept r t h W
    (fun A x R j=>D A x R j ∧ 0<j) := by
  rintro A x R j ⟨u,n⟩
  obtain ⟨i,l,c,d,m⟩:=e _ _ _ _ u
  obtain ⟨b,g,w,y⟩:=k _ _ _ _ c
  refine ⟨b,n,by omega,?_⟩
  intro X z x1 f g' p1 p2
  have :=y X z x1 f g' (by omega) p2
  omega

def Low (r t : Int) (W : Cost) :=
   ∀ a X b, Triple r t a X b → X.k≤r → gain r t W a X.a b≤0

theorem two (H : Range r t) (z : 0≤h) (base : fence r t W) (one : Low r t W)
    (three : accept r t h W (issue r t W))
    (five : accept r t h W (send r t W (issue r t W)))
    (six : ∀ A x R j, ¬send r t W (send r t W (issue r t W)) A x R j) :
    ¬Counter r t := by
  let D : Box:=fun A x R j=>issue r t W A x R j ∨ send r t W (issue r t W) A x R j
  have g : accept r t h W D := by
    rintro A x R j (k|k)
    · exact three _ _ _ _ k
    exact five _ _ _ _ k
  apply closed H (D:=D) (W:=W) _ z
  refine ⟨base,?_,one,?_,?_,?_⟩
  · intro A x R j k
    have v:=g _ _ _ _ k
    exact ⟨v.1,v.2.1,v.2.2.1⟩
  · intro a X Y b p v
    exact ⟨_,_,Or.inl ⟨a,X,p,rfl,rfl,v⟩,Int.le_refl _,Int.le_refl _⟩
  · intro A x R j k
    exact (g _ _ _ _ k).2.2.2
  rintro A x R j w X Y b rfl p l u v
  rcases w with m|m
  · exact ⟨_,_,Or.inr ⟨A,X,R,j,m,p,l,u,rfl,rfl,v⟩,Int.le_refl _,Int.le_refl _⟩
  exact False.elim (six Y b _ _ ⟨A,X,R,j,m,p,l,u,rfl,rfl,v⟩)

theorem twelve (base : fence 12 10 W) (one : Low 12 10 W)
    (three : accept 12 10 15 W (issue 12 10 W))
    (five : accept 12 10 15 W (send 12 10 W (issue 12 10 W)))
    (six : ∀ A x R j, ¬send 12 10 W (send 12 10 W (issue 12 10 W)) A x R j) :
    Birch.Packing 12 10 := by
  exact (Birch.pack (by decide) (by decide)).mp
    (two ⟨by decide,by decide⟩ (by decide) base one three five six)

theorem nine (hr : 16≤r) (base : fence r 9 W) (one : Low r 9 W)
    (three : accept r 9 14 W (issue r 9 W))
    (five : accept r 9 14 W (send r 9 W (issue r 9 W)))
    (six : ∀ A x R j, ¬send r 9 W (send r 9 W (issue r 9 W)) A x R j) :
    Birch.Packing r 9 := by
  exact (Birch.pack (by omega) (by omega)).mp
    (two ⟨by omega,by decide⟩ (by decide) base one three five six)
end E612.Pine
