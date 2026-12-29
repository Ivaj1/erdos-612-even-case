import CrestPulse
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

theorem moments (rank : 400*m≤r) (pos : 1≤i) (stop : i≤6*m) :
    5*r-9≤core r 9 (wave r (i-1)) (wave r i) ∧
    0≤3*book r i+(wave r i-wave r (i-1))+16*i+6*r ∧
    3*book r i+(wave r i-wave r (i-1))+16*i+6*r≤160*m ∧
    35≤3*book r i+4*i+rail r 9 5 (wave r (i-1)) (wave r i)+6*r ∧
    3*book r i+4*i+rail r 9 5 (wave r (i-1)) (wave r i)+6*r≤38 := by
  unfold rail med core wave book
  rcases mod6 i with e|e|e|e|e|e
  · simp only [stage,show (i-1)%6=5 by omega,show (i)%6=0 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=0 by omega,show (i)%6=1 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=1 by omega,show (i)%6=2 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=2 by omega,show (i)%6=3 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=3 by omega,show (i)%6=4 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i-1)%6=4 by omega,show (i)%6=5 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
theorem noBypass (rank : 400*m≤r) (pos : 1≤i) (o : i<j) (stop : j≤6*m)
    (a : 0≤k) (e : 10*k≤11*r)
    (u : Route r 9 k (wave r (i-1)) (wave r i) (wave r (j-1)) (wave r j) n₀ b)
    (w : n₀<j-i) : book r j-book r i<b := by
  have p:=moments rank pos (show i≤6*m by omega)
  have q:=moments rank (show 1≤j by omega) stop
  exact obstacle (by decide) a (h:=5) (by decide) (by unfold spread;omega) (by omega) u w
end E612.Crest
