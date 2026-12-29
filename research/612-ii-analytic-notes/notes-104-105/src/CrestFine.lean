import CrestMoment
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

def quota (i : Int) := stage i 128 70 113 85 113 70
def pt (r i : Int) : Pt := ⟨wave r i,pulse i,num (wave r i) (pulse i)⟩

theorem data (rank : 400*m≤r) (p : 1≤m) (l : 0≤i) (e : i≤6*m) :
    width r 9 (wave r i) ∧ 1≤pulse i ∧ 1≤quota i ∧ quota i≤128 ∧
    100*(wave r i+pulse i-1)≤quota i*r*pulse i ∧
    (i%2=0 ↔ r*pulse i<wave r i) ∧ quota i+quota (i+1)≤200 := by
  unfold width wave pulse quota
  rcases mod6 i with e|e|e|e|e|e
  · simp only [stage,show (i)%6=0 by omega,show (i+1)%6=1 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i)%6=1 by omega,show (i+1)%6=2 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i)%6=2 by omega,show (i+1)%6=3 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i)%6=3 by omega,show (i+1)%6=4 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i)%6=4 by omega,show (i+1)%6=5 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega
  · simp only [stage,show (i)%6=5 by omega,show (i+1)%6=0 by omega]
    simp only [Int.reduceEq,ite_true,ite_false]
    omega

theorem position (rank : 400*m≤r) (p : 1≤m) (l : 0≤i) (e : i≤6*m) :
    Good r 9 (pt r i) ∧ 100*(pt r i).k≤quota i*r ∧
    (i%2=0 ↔ r<(pt r i).k) := by
  obtain ⟨w,a,_,h,b,c,_⟩:=data rank p l e
  have g:=ceil_spec w.1 a
  have j : 100*num (wave r i) (pulse i)≤quota i*r := by
    by_cases f : quota i*r<100*num (wave r i) (pulse i)
    · have :=Int.mul_pos (show 0<100*num (wave r i) (pulse i)-quota i*r by omega)
        (show 0<pulse i by omega)
      grind
    omega
  have :=Int.mul_le_mul_of_nonneg_right h (show 0≤r by omega)
  refine ⟨basic w.1 a w.2 (by omega),j,?_⟩
  simp only [pt]
  rw [c]
  constructor
  · intro z
    by_cases v : num (wave r i) (pulse i)≤r
    · have :=Int.mul_le_mul_of_nonneg_right v (show 0≤pulse i by omega);omega
    omega
  · intro z
    have :=Int.mul_le_mul_of_nonneg_right
      (show r≤num (wave r i) (pulse i)-1 by omega) (show 0≤pulse i by omega);omega

theorem bond (rank : 400*m≤r) (p : 1≤m) (l : 0≤i) (e : i<6*m) :
    (pt r i).k+(pt r (i+1)).k≤2*r := by
  have :=(position rank p l (show i≤6*m by omega)).2.1
  have :=(position rank p (show 0≤i+1 by omega) (show i+1≤6*m by omega)).2.1
  have g:=(data rank p l (show i≤6*m by omega)).2.2.2.2.2.2
  have :=Int.mul_le_mul_of_nonneg_right g (show 0≤r by omega)
  rw [Int.add_mul] at this;omega

theorem checks (rank : 400*m≤r) (p : 1≤m) (l : 1≤i) (e : i<6*m) :
    Check r 9 (pt r (i-1)) (pt r i) (pt r (i+1)) := by
  have a:=bond rank p (show 0≤i-1 by omega) (by omega)
  rw [Int.sub_add_cancel] at a
  exact exactEdge (position rank p (show 0≤i by omega) (by omega)).1
    (position rank p (show 0≤i-1 by omega) (by omega)).1
    (position rank p (show 0≤i+1 by omega) (by omega)).1
    (by omega) (bond rank p (by omega) e) (rules r i).1
end E612.Crest
