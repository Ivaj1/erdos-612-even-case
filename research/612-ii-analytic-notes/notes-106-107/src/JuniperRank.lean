import JuniperInverse
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
abbrev Threshold := Int → Int → Int → Int
variable {N : Threshold}

def gain (r t : Int) (W : Cost) (a x b : Int) := W a x-W x b-x+t*r

structure Test (r t h : Int) (W : Cost) (N : Threshold) : Prop where
  start : ∀ a x k, k≤ -h → N a x k=0
  stop : ∀ a x k, h<k → N a x k=limit r t+1
  localStep : ∀ a X b k, Triple r t a X b → -h≤k → k≤h →
    slack X < need r t X a (limit r t-N a X.a k)+
       need r t X b (N X.a b (k+gain r t W a X.a b)-1)

structure Normal (r t h : Int) (W : Cost) (N : Threshold) : Prop extends Test r t h W N where
  soft : Beach.smooth W
  base : ∀ a x, width r t a → width r t x → N a x 0≤mid r t ∧ mid r t<N a x 1
  mono : ∀ a x i j, i≤j → N a x i≤N a x j

theorem span (H : Range r t) : 0≤mid r t ∧ mid r t≤limit r t := by
  have z:=degree H;have e:=H.hr
  have w:=Int.mul_nonneg (show 0≤2*r by omega) (show 0≤scale r t by unfold scale;omega)
  have :=middle r t
  unfold mid at *;omega

def code (r t : Int) (W : Cost) (P : Price) (N : Threshold) :=
  ∀ a x k n, 0≤n → n≤limit r t → (N a x k≤n ↔ W a x+k≤P a x n)

theorem encode (H : Range r t) (g : Band r t h W P) :
    ∃ N, code r t W P N ∧ ∀ a x k, 0≤N a x k ∧ N a x k≤limit r t+1 := by
  have z:=span H
  let ok (a x k n : Int):= n=limit r t+1 ∨ 0≤n ∧ n≤limit r t ∧ W a x+k≤P a x n
  have choose (a x k : Int) : ∃ n, ok a x k n ∧ ∀ m, ok a x k m → n≤m :=
    minInt (b:=0) (c:=limit r t+1) (by intro i p;unfold ok at p;omega) (.inl rfl)
  let N : Threshold:=fun a x k=> Classical.choose (choose a x k)
  have spec (a x k : Int) : ok a x k (N a x k) ∧ ∀ m, ok a x k m → N a x k≤m :=
    Classical.choose_spec (choose a x k)
  refine ⟨N,?_,?_⟩
  · intro a x k n e f
    constructor
    · intro v
      have :=g.price.up a x _ _ v
      have p:=(spec a x k).1;unfold ok at p;omega
    intro v;exact (spec _ _ _).2 _ (.inr ⟨e,f,v⟩)
  intro a x k
  have p:=(spec a x k).1;unfold ok at p;omega

theorem normalize (H : Range r t) (g : Band r t h W P) : ∃ N, Normal r t h W N := by
  obtain ⟨N,c,b⟩:=encode H g
  have u:=span H
  refine ⟨N,⟨?_,?_,?_⟩,g.soft,?_,?_⟩
  · intro a x k l
    have :=c a x k 0 (by decide) (by omega)
    have :=g.radius a x 0;have :=b a x k;omega
  · intro a x k l
    have :=c a x k (limit r t) (by omega) (Int.le_refl _)
    have :=g.radius a x (limit r t);have :=b a x k;omega
  · intro a X b k f _ _
    apply Int.lt_of_not_ge
    intro v
    obtain ⟨i,j,l,e,w⟩:=(splitBudget f).mp v
    have z:=rangeLoad l.lhs;have y:=rangeLoad l.rhs
    have :=c a X.a k (limit r t-load r t X a i) (by omega) (by omega)
    have :=c X.a b (k+gain r t W a X.a b) (load r t X b j) y.1 y.2
    have :=g.price.step _ _ _ _ _ l
    unfold gain at *;omega
  · intro a x e f
    have :=g.price.base _ _ e f
    have :=c a x 0 _ u.1 u.2;have :=c a x 1 _ u.1 u.2;omega
  intro a x i j d
  have p:=b a x i;have l:=b a x j
  by_cases e : N a x j≤limit r t
  · have :=c a x i _ l.1 e;have :=c a x j _ l.1 e;omega
  omega
end E612.Juniper
