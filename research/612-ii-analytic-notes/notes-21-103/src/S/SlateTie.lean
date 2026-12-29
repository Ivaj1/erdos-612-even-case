import SlateCut
import SlateRound
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def packet12 : List Arc := [
  ⟨97,97,[⟨13,16,1⟩,⟨10,18,2⟩,⟨9,17,3⟩,⟨8,17,5⟩,⟨6,18,6⟩,⟨5,17,8⟩,⟨3,17,9⟩,⟨2,18,10⟩,⟨1,16,13⟩]⟩,
  ⟨57,57,[⟨12,16,2⟩,⟨8,17,3⟩,⟨4,20,4⟩,⟨3,17,8⟩,⟨2,16,12⟩]⟩]

def tied : List Pt → Bool
| [] => false
| X::xs =>
  let Z := (X::xs).getLastD X
  through 12 10 Z X Z (X::xs) && decide ((X::xs).length=122 ∧ fee (X::xs)=0)

theorem tieCheck : tied (points 12 10 (word 12 packet12))=true := by decide +kernel

theorem tie : ∃ X Z s, Scan 12 10 Z X s Z X ∧ s.length=122 ∧ fee s=0 := by
  have e:=tieCheck
  generalize points 12 10 (word 12 packet12)=s at e
  cases s with
  | nil => contradiction
  | cons X s =>
    simp only [tied,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨_,_,_,legal e.1,e.2⟩

theorem tenBudget {u v : HalfCore.Seq} (a : law 12 10 u v) (j : Nat) :
    HalfCore.total (tax 12 10 5 u v) j 3=v (j+2)-10+5*(30-v (j+1)-v (j+2)-v (j+3)) := by
  simpa using triple 5 a j
end E612.Slate
