import PineTwo
namespace E612.Pine
open Large Quoin Cedar Juniper
open HalfCore (total)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt} {W : Cost} {M : Mark}

variable {D D' D'' : Box} {e : Int}

def east (r t : Int) (W : Cost) :=
    ∀ a x b c, width r t a → width r t x → width r t b → width r t c →
    b≤c → W a x-W x c≤W a x-W x b

def leastLow (r t a x : Int) :=
  max 1 (t*(3*r-1)+up x r-a-x)

theorem minLow (hr : 2≤r) (f : Triple r t a X b) (u : X.k≤r) :
    leastLow r t a X.a≤b := by
  have v:=f.rule;have w:=f.rw.1
  have z:=f.good.2.2.1
  have l:=f.good.2.2.2.2.2.2
  have :=Int.mul_le_mul_of_nonneg_right u (show 0≤X.u by omega)
  have :=(round (x:=X.a) (p:=X.u) (c:=r) (by omega)).mpr (by omega)
  unfold leastLow;omega

theorem singleton (hr : 2≤r) (s : east r t W)
    (f : ∀ a x, width r t a → width r t x → gain r t W a x (leastLow r t a x)≤0) :
    Low r t W := by
  intro a X b l h
  have u:=(minLow hr l h)
  have v : width r t X.a :=⟨l.good.1,l.good.2.1⟩
  have w : width r t (leastLow r t a X.a):=⟨by unfold leastLow;omega,by have :=l.rw.2;omega⟩
  have :=s _ _ _ _ l.lw v w l.rw u
  have :=f _ _ l.lw v
  unfold gain at *;omega

theorem split (a b : Int) (X Y : Pt) :
    rise r t W a X Y b=gain r t W a X.a Y.a+gain r t W X.a Y.a b := by
  unfold rise gain;omega

theorem discard (P : Pair r t a X Y b)
    (peak : ∀ a Y b, Triple r t a Y b → r<Y.k → gain r t W a Y.a b≤e)
    (i : k+gain r t W a X.a Y.a≤ -e) : k+rise r t W a X Y b≤0 := by
  have :=peak _ _ _ P.snd P.high
  rw [split];omega

theorem stopLater (s : east r t W) (f : Triple r t a X b)
    (i : width r t c) (m : b≤c) (y : k+gain r t W a X.a b≤l) :
    k+gain r t W a X.a c≤l := by
  have :=s _ _ _ _ f.lw ⟨f.good.1,f.good.2.1⟩ f.rw i m
  unfold gain at *;omega

theorem issueLater (P : Pair r t a X Y b) (P' : Pair r t c Z Y b)
    (v : X.a=Z.a) (s : W c Z.a≤W a X.a)
    (b1 : 2*r=Y.k ∨ X.a≤(2*r-Y.k)*X.u)
    (p : 0<rise r t W c Z Y b) :
    holds (issue r t W) Y b (rest r Z Y) (rise r t W c Z Y b) := by
  have k : rise r t W c Z Y b≤rise r t W a X Y b := by unfold rise; omega
  refine ⟨_,_,⟨a,X,P,rfl,rfl,by omega⟩,?_,k⟩
  unfold rest Large.tax
  rcases b1 with h|h
  · rw [h,Int.sub_self,Int.zero_mul,Int.zero_mul,v];omega
  omega

theorem includesTrans (u : includes D D') (v : includes D' D'') :
    includes D D'' := by
  intro A x R k s
  obtain ⟨a,b,f,g,q⟩:=u _ _ _ _ s
  obtain ⟨i,j,t,u,v⟩:=v _ _ _ _ f
  exact ⟨i,j,t,by omega,by omega⟩

def Positive (D : Box) := ∀ A x R k, D A x R k → 0<k
theorem paidSmall (f : includes D D') (g : Positive D)
    (j : accept r t h W D') : accept r t h W D := by
  intro A x R k w
  exact less f j _ _ _ _ ⟨w,g _ _ _ _ w⟩

theorem compactTwo (H : Range r t) (z : 0≤h) (base : fence r t W) (one : Low r t W)
    (a : includes (issue r t W) D) (b : includes (send r t W D) D')
    (three : accept r t h W D) (five : accept r t h W D')
    (six : ∀ A x R j, ¬send r t W D' A x R j) :
    ¬Counter r t := by
  have u:=includesTrans (leads (r:=r) (t:=t) (W:=W) a) b
  refine two H z base one (paidSmall a ?_ three) (paidSmall u ?_ five) ?_
  · rintro A x R k ⟨_,_,_,_,_,i⟩;exact i
  · rintro A x R k ⟨_,_,_,_,_,_,_,_,_,_,i⟩;exact i
  intro A x R j m
  obtain ⟨i,k,f,_⟩:=leads u A x R j m
  exact six A x _ _ f

end E612.Pine
