import AshClosureLaw
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
inductive Due (r t : Int) : Node → Int → Prop where
| zero {I : Node} : Due r t I 0
| pass {I J K : Node} {b z y : Int} : need r t I J (2*b) → pool r t J K z →
    Due r t K y → y≤z → z-y<b → Due r t I (b-z+y)

def Law (r t : Int) := ∀ I J x z, Due r t I x → pool r t I J z → x≤z

theorem embed (a : Due r t I x) : Load r t I x := by
  induction a with
  | zero => exact .zero
  | pass u v _ k f ih => exact .more u v ih k f

theorem necessary (h : Range r t) (g : ¬Counter r t) : Law r t := by
  intro I J x z a d
  have :=(clear h g).2 _ _ _ _ _ (embed a) .zero d
  omega

theorem joint (g : Law r t) (a : Due r t I x) (c : Due r t J y) (p : pool r t I J z) :
    x+y≤z := by
  induction a generalizing J y z with
  | zero => have :=g _ _ _ _ c (flip p);omega
  | @pass I H K b w v n d _ k f ih =>
    have :=g _ _ _ _ c (flip p)
    by_cases u : z-y<b
    · have v0:=Due.pass (exchange n) p c (by omega) u
      have :=ih v0 (flip d)
      omega
    omega

theorem sizeDue (h : Range r t) (p : Due r t I x) : 0≤x ∧ x≤2*t-2 :=
  bounded h (embed p)

theorem shortPool (h : Range r t) (n : need r t I J (2*b)) (q : Due r t K y)
    (l : y≤z) (a : z-y<b) : 0≤z ∧ z≤4*t-5 ∧ 1≤b-z+y ∧ b-z+y≤2*t-2 := by
  have :=sizeDue h q;have :=needOk n;omega

theorem smallLaw (h : Range r t) :
    Law r t ↔ ∀ I J x z, Due r t I x → pool r t I J z → z≤2*t-3 → x≤z := by
  constructor
  · exact fun g I J x z a b _=>g I J x z a b
  intro g I J x z a b
  by_cases k : z≤2*t-3
  · exact g I J x z a b k
  have :=sizeDue h a;omega
end E612.Oak
