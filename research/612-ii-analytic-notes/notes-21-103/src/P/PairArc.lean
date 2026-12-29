import LargePort
namespace E612.Pairing
open E612.Large
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {t P H A B p q u v z w x y f g : Int}

variable {X Y Z : Pt} {i j k : Int}
def cell (x p : Int) : Pt := ⟨x,p,num x p⟩

def rank (t : Int) (X : Pt) (j : Int) := Good 3 t X ∧ X.k≤j

theorem amount (a : 1≤x) (b : x≤16*t) (c : 1≤p) (d : x≤i*p) (e : i≤6) :
    rank t (cell x p) i := by
  have h : num x p≤i := by
    have m := (ceil_spec a c).2.1
    by_cases g : i<num x p
    · have := Int.mul_le_mul_of_nonneg_right (show i≤num x p-1 by omega) (show 0≤p by omega)
      omega
    omega
  exact ⟨basic a c (by omega) (by omega),h⟩

theorem clean (l : rank t X i) (a : rank t Y j) (b : rank t Z k)
    (c : i+j≤6) (d : j+k≤6)
    (h : X.a+Y.a+Z.a=8*t+Y.u) : Check 3 t X Y Z := by
  have := l.2;have := a.2;have := b.2
  exact exactEdge a.1 l.1 b.1 (by omega) (by omega) (by omega)

theorem pair (l : rank t X 1) (a : rank t Y 5) (b : rank t Z 5)
    (c : Y.u=Z.u) (d : Y.a+Z.a≤6*Y.u)
    (h : X.a+Y.a+Z.a=8*t+Y.u) : Check 3 t X Y Z := by
  have := l.2;have := a.2
  refine ⟨a.1,by omega,?_⟩
  rw [Good.zero l.1 (by omega)]
  have m := a.1.2.2.2.2.2.2
  unfold tax
  rw [←c,Int.sub_mul];omega

end E612.Pairing
