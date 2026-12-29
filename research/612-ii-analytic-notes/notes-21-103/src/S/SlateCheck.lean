import SlateCross
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def fine (x y b : Int) : List Pt → Bool
| [] => false
| X::xs =>
  let Z := (X::xs).getLastD X
  let v : Decidable (node x ∧ node y ∧ X.a=x ∧ Z.a=346-y ∧ endOk X ∧ endOk Z ∧
        fee (X::xs)-115=b) := by unfold node endOk Good;infer_instance
  through 12 10 Z H H (X::xs) && @decide _ v

theorem done (w : fine x y b ys=true) : way x y b := by
  cases ys with
  | nil => contradiction
  | cons X s =>
    simp only [fine,Bool.and_eq_true,decide_eq_true_eq] at w
    obtain ⟨e,a,d,f,g,u,v,m⟩:=w
    exact ⟨_,a,d,X,_,_,f,g,u,v,legal e,rfl,m⟩

def testRoad (x y b : Int) (s : Arc) :=
  let v:= (link 12 ((x-s.left-5)/14).toNat (s.left+5)).reverse
  let w:= (v.drop 1 ++ [5]) ++ write 12 (s.left+5) 5 s.steps ++
    [5] ++ link 12 ((341-y-s.right)/14).toNat (s.right+5)
  fine x y b (decorate 350 5 5 w.dropLast)
theorem fromTest {s : Arc} (v : testRoad x y b s=true) : way x y b := done v
end E612.Slate
