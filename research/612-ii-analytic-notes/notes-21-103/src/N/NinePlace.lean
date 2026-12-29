import MidHeavy
namespace E612.Nine
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}
def error (p q w : Int) :=
  max 0 (p*(9-p-9*(2*q-27))+max 0 ((p-q)*(q+p-w)))

def Position (r x L p q w : Int) (k A B : Rat) : Prop :=
  0≤k ∧ k≤1 ∧ ((r:Rat)+9)*A=x-((q:Rat)-w)*k ∧ ((r:Rat)+9)*B=L+((q:Rat)-p)*k
def Along (p q : Int) (r x L : Int) (h : Int) :=
  q*x≤p*(x+L+(2*q-27)*(r+9))+h
theorem endpoint (s : Jump r L x y z R p q w) :
    q*x≤p*(x+L+(2*q-27)*(r+9))+p*(9-p-9*(2*q-27)) ∧
    q*R≤p*(R+z+(2*q-27)*(r+9))+p*(9-p-9*(2*q-27))-(q-p)*(q+p-w) := by
  have := congrArg (fun a => p*a) s.triple
  have := congrArg (fun a => p*a) s.left
  have := congrArg (fun a => q*a) s.right
  have := congrArg (fun a => p*a) s.right
  have := s.first;grind

theorem reaches (s : Jump r L x y z R p q w) :
    Along p q r x L (error p q w) ∧ Along p q r R z (error p q w) := by
  have := endpoint s; unfold Along error
  have g : (p-q)*(q+p-w)= -((q-p)*(q+p-w)) := by grind
  omega

theorem strictEnds (s : Jump r L x y z R p q w) (h : p+q+w≤27) :
    Along p q r x L (-1) ∧ Along p q r R z (-1) := by
  have hq:=enough s.toWindow (by omega);unfold legal at hq
  have p1:=s.hp;have w1:=s.hw
  have := Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q+p-w by omega)
  have := Int.mul_pos p1 (show 0< - (9-p-9*(2*q-27)) by omega)
  have t : p*(-(9-p-9*(2*q-27)))= -(p*(9-p-9*(2*q-27))) := by grind
  have := endpoint s;unfold Along;omega

theorem reflect (s : Jump r L x y z R p q w) (v : Position r x L p q w k A B) :
    Position r z R w q p (1-k) B A := by
  rcases v with ⟨a,b,c,d⟩
  have := congrArg (fun a : Int => (a:Rat)) s.left
  have := congrArg (fun a : Int => (a:Rat)) s.right
  unfold Position;grind

theorem blend {u : Int} (s : Jump r L x y z R p q w) (v : Position r x L p q w k A B)
    (v1 : Along p q r x L u ∧ Along p q r R z u) (sl : (u:Rat)≤((r:Rat)+9)*d) :
    (q:Rat)*A≤(p:Rat)*(A+B+2*q-27)+d := by
  rcases v with ⟨a,b,c,f⟩
  have x1 := congrArg (fun t : Int => (t:Rat)) s.left
  have x2 := congrArg (fun t : Int => (t:Rat)) s.right
  have n : 0<(r:Rat)+9 := by have := Rat.intCast_le_intCast.mpr s.hr;grind
  have eq1 : ((r:Rat)+9)*A=(1-k)*x+k*R := by grind
  have eq2 : ((r:Rat)+9)*B=(1-k)*L+k*z := by grind
  unfold Along at v1
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr v1.1) (show 0≤1-k by grind)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr v1.2) a
  have := congrArg (fun t => (q:Rat)*t) eq1
  have := congrArg (fun t => (p:Rat)*t) eq1
  have := congrArg (fun t => (p:Rat)*t) eq2
  apply Rat.le_of_mul_le_mul_left _ n;grind


theorem exactSide (s : Jump r L x y z R p q w) (v : Position r x L p q w k A B)
    (h : p+q+w≤27) : (q:Rat)*A<(p:Rat)*(A+B+2*q-27) := by
  rcases v with ⟨a,b,c,f⟩
  have x1 := congrArg (fun t : Int => (t:Rat)) s.left
  have x2 := congrArg (fun t : Int => (t:Rat)) s.right
  have n : 0<(r:Rat)+9 := by have := Rat.intCast_le_intCast.mpr s.hr;grind
  have eq1 : ((r:Rat)+9)*A=(1-k)*x+k*R := by grind
  have eq2 : ((r:Rat)+9)*B=(1-k)*L+k*z := by grind
  have v1:=strictEnds s h
  unfold Along at v1
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr v1.1) (show 0≤1-k by grind)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr v1.2) a
  have := congrArg (fun t => (q:Rat)*t) eq1
  have := congrArg (fun t => (p:Rat)*t) eq1
  have := congrArg (fun t => (p:Rat)*t) eq2
  apply Rat.lt_of_mul_lt_mul_left _ (by exact Rat.le_of_lt n);grind

theorem spill (s : Jump r L x y z R p q w) (v : Position r x L p q w k A B)
    (hr : 100000≤r) :
    (q:Rat)*A≤(p:Rat)*(A+B+2*q-27)+(error p q w:Rat)/100000 := by
  have := Rat.intCast_le_intCast.mpr hr
  have hn:=Rat.intCast_nonneg.mpr (show 0≤error p q w by unfold error;omega)
  have := Rat.mul_nonneg (show 0≤(r:Rat)+9-100000 by grind) hn
  exact blend s v (reaches s) (by grind)

theorem edgeCase (s : Jump r L x y z R 14 13 1)
    (v : Position r x L 14 13 1 k A B) : B<1 := by
  have t:=s.near;unfold full at t
  have l : L<r := by have := s.last;have := s.triple;have := s.left;omega
  have := Rat.intCast_lt_intCast.mpr l
  have h:=Rat.intCast_le_intCast.mpr s.hr
  rcases v with ⟨_,_,_,_⟩
  by_cases z : B<1
  · exact z
  have := Rat.mul_nonneg (show 0≤B-1 by grind) (show 0≤(r:Rat)+9 by grind)
  grind

end E612.Nine
