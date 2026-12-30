import OakCash
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)

def paid (r t : Int) (I : Node) (x : Int) :=
  (safe r t I ∧ ask r t I x) ∨ ∃ J, off r t I J ∧ room r t J (-x)

def exit (r t : Int) (I : Node) (x : Int) :=
  (safe r t I → room r t I x) ∧
  (∀ J, off r t I J → ask r t J (-x))

theorem move (h : Law r t) (v : paid r t I x) (e : edge r t I J (2*b)) :
    exit r t J (b-x) := by
  rcases v with ⟨s,a⟩|⟨K,k,c⟩
  · refine ⟨fun q=>give a ⟨s,q,e⟩,?_⟩
    intro M z;rw [show -(b-x)=x-b by omega]
    exact append a ⟨s,J,e,z⟩
  constructor
  · intro q
    have f : edge r t J I (2*b):=⟨opposite e.1,by have :=e.2;omega⟩
    rw [show b-x=b+ -x by omega];exact prepend c ⟨q,I,f,k⟩
  intro M z
  by_cases n : b<0
  · have l : need r t K M (2*(-b)):=⟨by omega,I,J,by rw [show -(2*(-b))=2*b by omega];exact e,k,z⟩
    rw [show -(b-x)=x+ -b by omega];exact demand h c l
  have :=positive h c;exact stay z.2.2 (by omega)

theorem turn (h : Range r t) (u : t≤r) (a : Law r t)
    (i : live r t I.1 I.2) (j : live r t J.1 J.2)
    (g : link r t I.1 I.2 J.1 J.2) (e : exit r t I b) : paid r t J (-b) := by
  by_cases l : fits r t I.1 I.2
  · have s : safe r t I:=⟨i,l⟩
    have c:=e.1 s
    by_cases f : fits r t J.1 J.2
    · have z : safe r t J:=⟨j,f⟩
      have :=positive a c
      exact .inl ⟨z,stay z (by omega)⟩
    exact .inr ⟨I,⟨f,swap g,s⟩,by rw [Int.neg_neg];exact c⟩
  have z : safe r t J := ⟨j,(choice h.hr u i j g).resolve_left l⟩
  exact .inl ⟨z,e.2 J ⟨l,g,z⟩⟩
end E612.Oak
