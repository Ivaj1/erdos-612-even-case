import BeachMedian
namespace E612.Crest
open E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i m : Int} {n : Nat}
variable {H J K M N : Pt} {a p q : Int}
variable {n₀ v₀ h₀ h k l o s u : Int}

def stage (i v w x y z a : Int) :=
  if i%6=0 then v else if i%6=1 then w else if i%6=2 then x
  else if i%6=3 then y else if i%6=4 then z else a
def wave (r i : Int) :=
  stage i (5*r+9) (11*r-18*(i/6)) (11*r+18*(i/6)) (5*r+1)
    (11*r-4-18*(i/6)) (11*r+4+18*(i/6))
def pulse (i : Int) := stage i 4 18 10 6 10 18
def book (r i : Int) :=
  10*(i/6)+stage i 0 (-4*r+9) (-2*r+9-18*(i/6)) 9 (-4*r+10) (-2*r+6-18*(i/6))

theorem mod6 (i : Int) : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
theorem rules (r i : Int) :
    wave r (i-1)+wave r i+wave r (i+1)=9*(3*r-1)+pulse i ∧
    book r (i+1)=book r i+wave r i-9*r := by
  unfold wave pulse book
  rcases mod6 i with e|e|e|e|e|e
  · simp only [stage,show (i-1)%6=5 by omega,show (i)%6=0 by omega,show (i+1)%6=1 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=0 by omega,show (i)%6=1 by omega,show (i+1)%6=2 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=1 by omega,show (i)%6=2 by omega,show (i+1)%6=3 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=2 by omega,show (i)%6=3 by omega,show (i+1)%6=4 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=3 by omega,show (i)%6=4 by omega,show (i+1)%6=5 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=4 by omega,show (i)%6=5 by omega,show (i+1)%6=0 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
end E612.Crest
