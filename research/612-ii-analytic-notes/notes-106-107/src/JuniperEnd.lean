import JuniperArc
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
def fence (r t : Int) (W : Cost) :=
  ∀ a x, width r t a → width r t x → -2*(t*(3*r-1))≤W a x ∧ W a x≤2*(t*(3*r-1))

theorem choose (H : Range r t) (u : ¬Counter r t) :
    ∃ W, fits r t W ∧ Beach.smooth W ∧ fence r t W := by
  have :=degree H
  have k:=canonical H (j:=0) (by decide) (by omega)
  obtain ⟨W,g,f,_⟩:=Beach.choose k u
  refine ⟨W,g.1,f,?_⟩
  intro a x b c
  have :=g.2 a x;have :=k.cap;have :=H.ht
  unfold Quoin.bound at *;unfold width at *;omega

theorem lowerCost (H : Range r t) (q : Slim r t) (u : ¬Counter r t) (w : fence r t W)
    (b : width r t a) (g : width r t x) (s : End r t W a x n c) :
    -Cedar.bound r t-2*(t*(3*r-1))≤c := by
  suffices ∃ y, Route r t a x n y ∧ y-2*(t*(3*r-1))≤c by
    obtain ⟨y,e,r1⟩:=this;have :=Cedar.lower H q u e;omega
  clear H q u
  induction s with
  | stop e => exact ⟨0,.stop,by have :=w _ _ b g;omega⟩
  | next k p f ih =>
    obtain ⟨z,v,h⟩:=ih ⟨k.good.1,k.good.2.1⟩ k.rw
    exact ⟨_,.more k p v,by omega⟩

def cost (r t : Int) (W : Cost) (a x n c : Int) :=
  c=4*(t*(3*r-1)) ∨ width r t a ∧ width r t x ∧ End r t W a x n c

structure Law (r t : Int) (W : Cost) (P : Price) : Prop where
  up : ∀ a x m n : Int, m≤n → P a x m≤P a x n
  base : ∀ a x, width r t a → width r t x → P a x (mid r t)=W a x
  step : ∀ a X b i j, Tile r t a X b i j →
    P a X.a (limit r t-load r t X a i)-P X.a b (load r t X b j)≤X.a-t*r

theorem extend (H : Range r t) (q : Slim r t) (u : ¬Counter r t)
    (w : fence r t W) (f : fits r t W) : ∃ P, Law r t W P := by
  have l:=degree H
  have rt:=Int.mul_le_mul_of_nonneg_left (show r≤3*r-1 by have :=H.hr;omega)
    (show 0≤t by have :=H.ht;omega)
  have t0:=(canonical H (j:=0) (by decide) (by omega)).pos
  have low (a x n c : Int) (k : cost r t W a x n c) :
      -Cedar.bound r t-2*(t*(3*r-1))≤c := by
    rcases k with e|⟨b,g,v⟩
    · unfold Cedar.bound;omega
    exact lowerCost H q u w b g v
  have take (a x n : Int) :
      ∃ y, cost r t W a x n y ∧ ∀ i, cost r t W a x n i → y≤i :=
    minInt (low a x n) (c:=4*(t*(3*r-1))) (.inl rfl)
  let P : Price:=fun a x n=>Classical.choose (take a x n)
  have minP (a x n : Int) : cost r t W a x n (P a x n) ∧ ∀ i, cost r t W a x n i → P a x n≤i :=
    Classical.choose_spec (take a x n)
  have e (a x n : Int) (b : width r t a) (g : width r t x) (j : n≤mid r t) :
      P a x n≤W a x := (minP a x n).2 _ (.inr ⟨b,g,.stop j⟩)
  refine ⟨P,?_,?_,?_⟩
  · intro a x m n h
    apply (minP a x m).2
    rcases (minP a x n).1 with k|⟨b,g,d⟩
    · exact .inl k
    exact .inr ⟨b,g,weaken d h⟩
  · intro a x b g
    have :=e a x _ b g (Int.le_refl _)
    rcases (minP a x (mid r t)).1 with k|⟨_,_,v⟩
    · have :=w a x b g;omega
    have :=floorMid H q f v;omega
  intro a X b i j k
  have g : width r t X.a :=⟨k.good.1,k.good.2.1⟩
  rcases (minP X.a b (load r t X b j)).1 with y|⟨_,_,v⟩
  · by_cases p : X.k≤r
    · have :=e X.a b _ g k.rw (easy k.rhs p)
      have :=w X.a b g k.rw;omega
    have :=big k.lhs (by omega);have :=middle r t
    have :=e a X.a (limit r t-load r t X a i) k.lw g (by omega)
    have :=w a X.a k.lw g;have :=g.1;omega
  have :=(minP a X.a (limit r t-load r t X a i)).2 _
    (.inr ⟨k.lw,g,.next k (by omega) v⟩)
  omega
end E612.Juniper
