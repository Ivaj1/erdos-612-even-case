import OakTransfer
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)

inductive Series (r t : Int) : Node → Node → Int → Prop where
| one {I J : Node} {z : Int} : pool r t I J z → Series r t I J z
| next {I J K M : Node} {a b z : Int} : Series r t I J a → need r t J K (2*b) →
    pool r t K M z → Series r t I M (a-b+z)

def balanced (r t : Int) := ∀ I J b, Series r t I J b → 0≤b

theorem stringCost {G : Fund} (v : Routing r t G) (s : Series r t I J b) :
    G I+G J≤2*b := by
  induction s with
  | one e => exact shareMax v e
  | next _ n u ih =>
    have :=v.charge _ _ _ n;have :=shareMax v u;omega

theorem anchors (s : Series r t I J b) : safe r t I ∧ safe r t J := by
  induction s with
  | one v =>
    obtain ⟨_,_,_,_,_,l,k,_⟩:=v;exact ⟨(ends l).1,(ends k).1⟩
  | next _ _ u ih =>
    obtain ⟨_,_,_,_,_,_,k,_⟩:=u;exact ⟨ih.1,(ends k).1⟩

theorem realize (a : Due r t I x) (d : pool r t I J z) :
    ∃ K, Series r t K J (z-x) := by
  induction a generalizing J z with
  | zero => exact ⟨_,by rw [Int.sub_zero];exact .one d⟩
  | @pass I H M b w y n f _ _ _ ih =>
    obtain ⟨K,h⟩:=ih (flip f)
    exact ⟨K,by rw [show z-(b-w+y)=w-y-b+z by omega];exact .next h (exchange n) d⟩

theorem exactSeries (h : Range r t) (u : t≤r) : ¬Counter r t ↔ balanced r t := by
  constructor
  · intro p I J b s
    obtain ⟨G,g⟩:=seed h p
    have :=stringCost g s;have :=g.seed _ (anchors s).1;have :=g.seed _ (anchors s).2;omega
  intro g;apply sufficient h u
  intro I J x z a e;obtain ⟨K,p⟩:=realize a e
  have :=g _ _ _ p;omega

theorem alternative (h : Range r t) (u : t≤r) (w : Counter r t) :
    (∃ I J z, pool r t I J z ∧ z<0) ∨
    (∃ I J K x z, Due r t I x ∧ pool r t I J z ∧ 0≤z ∧ z<x ∧ x≤2*t-2 ∧
      Series r t K J (z-x)) := by
  by_cases p : ∃ I J z, pool r t I J z ∧ z<0
  · exact .inl p
  right
  by_cases g : ∃ I J x z, Due r t I x ∧ pool r t I J z ∧ z<x
  · obtain ⟨I,J,x,z,a,d,k⟩:=g
    obtain ⟨K,c⟩:=realize a d
    exact ⟨I,J,K,x,z,a,d,Int.le_of_not_gt (fun l=>p ⟨_,_,_,d,l⟩),k,(sizeDue h a).2,c⟩
  have v : Law r t:=fun I J x z a d=>Int.le_of_not_gt (fun l=>g ⟨_,_,_,_,a,d,l⟩)
  exact False.elim (sufficient h u v w)
end E612.Oak
