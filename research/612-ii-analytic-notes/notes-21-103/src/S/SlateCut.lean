import SlatePrice
import SlateCover
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def divideHand (x z b : Int) (n : Nat) :=
  (∃ (m : Nat) (c : Int), m<n ∧ hand x z c m ∧ c≤b) ∨
  (∃ (m k : Nat) (y c d : Int), m<n ∧ k<n ∧ hand x y c m ∧
       hand (reflect y) z d k ∧ c+d+toll y≤b)

def bare (x z b : Int) (n : Nat) := hand x z b n ∧ ¬divideHand x z b n
def works (i : Int) := ∀ x z b n, bare x z b n → supply i x+supply i z≤2*b

theorem universal (a : 2≤i) (d : i≤4) (q : works i) (h : hand x z b n) :
    supply i x+supply i z≤2*b := by
  induction n using Nat.strongRecOn generalizing x z b with
  | ind n ih =>
    by_cases g : divideHand x z b n
    · rcases g with ⟨m,c,w,f,t⟩|⟨m,k,y,c,u,g,e,f,p,t⟩
      · have :=ih m w f;omega
      · have :=ih m g f;have :=ih k e p;have :=balance a d f.2.1;omega
    exact q x z b n ⟨h,g⟩

theorem twelve : ¬Counter 12 10 ↔ ∃ i : Int, 2≤i ∧ i≤4 ∧ works i := by
  constructor
  · intro p
    obtain ⟨i,a,d,f⟩:=symmetric p
    exact ⟨i,a,d,fun x z b n h=>f x z b n h.1⟩
  · rintro ⟨i,a,d,h⟩ p
    obtain ⟨b,⟨n,q⟩,v⟩:=cover p
    have r : hand 173 173 b n :=q
    have := universal a d h r
    have z :=balance a d (x:=173) (by unfold node;omega)
    change supply i 173+supply i 173+2*0=0 at z
    omega

theorem obstruction : Counter 12 10 ↔
    ∀ i : Int, 2≤i → i≤4 → ∃ x z b n, bare x z b n ∧ 2*b<supply i x+supply i z := by
  constructor
  · intro p i a d
    by_cases h : ∃ x z b n, bare x z b n ∧ 2*b<supply i x+supply i z
    · exact h
    · exfalso;apply (twelve.mpr ⟨i,a,d,?_⟩) p
      intro x z b n q
      exact Int.le_of_not_gt fun f=>h ⟨x,z,b,n,q,f⟩
  · intro f
    by_cases p : Counter 12 10
    · exact p
    obtain ⟨i,a,d,h⟩:=twelve.mp p
    obtain ⟨x,z,b,n,g,l⟩:=f i a d
    have :=h x z b n g;omega
end E612.Slate
