import ReedDirect
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {r t s a b c e m l v x y p q w z d j u n i k : Int}
variable {D H E A B G J K X Y U P Q F N W L Z : Int}

structure Step where
  p : Int
  q : Int
  w : Int
deriving Repr, DecidableEq

def write (r : Int) : Int → Int → List Step → List Int
 | _, _, [] => []
 | x, h, t::ts =>
   let z:=h+t.q-t.p
   let y:=30*r-10+t.q-x-z
   x::y::z::write r (x+t.w-t.q) z ts

def link (r : Int) : Nat → Int → List Int
 | 0, _ => []
 | k+1, b => (30*r-14-b)::(b+14)::5::link r k (b+14)

structure Arc where
  left : Int
  right : Int
  steps : List Step
deriving Repr, DecidableEq

def Arc.amount (r : Int) (s : Arc) (nextD : Int) :=
  (30*r-24-s.right-nextD)/14

def make (r start : Int) : List Arc → List Int
| [] => []
| s::xs =>
  let nextD:=(xs.head?.map Arc.left).getD start
  let k:=s.amount r nextD
  write r (s.left+5) 5 s.steps ++ [5] ++ link r k.toNat (s.right+5) ++ make r start xs

def word (r : Int) (xs : List Arc) : List Int := make r ((xs.head?.map Arc.left).getD 0) xs

def counts (r : Int) (xs : List Arc) (k : Int) : Bool :=
  let v:=word r xs
  closed r 10 (points r 10 v) && ((v.length:Int)==k) && (v.sum==10*r*k-1)
theorem signs {xs : List Arc} (h : counts r xs k=true) :
    Counter r 10 ∧ ((word r xs).length:Int)=k ∧ (word r xs).sum=10*r*k-1 := by
  simp only [counts,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨direct h.1.1,h.1.2,h.2⟩
end E612.Slate
