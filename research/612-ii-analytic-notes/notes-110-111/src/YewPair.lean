import LargePort
namespace E612.Yew
open E612.Large
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {t P H A B p q u v z w x y f g : Int}

variable {X Y Z : Pt} {i j k : Int}
def cell (x p : Int) : Pt := ⟨x,p,num x p⟩

def rank (t : Int) (X : Pt) (j : Int) := Good 4 t X ∧ X.k≤j

theorem amount (a : 1≤x) (b : x≤22*t) (c : 1≤p) (d : x≤i*p) (e : i≤8) :
    rank t (cell x p) i := by
  have h : num x p≤i := by
    have m := (ceil_spec a c).2.1
    by_cases g : i<num x p
    · have := Int.mul_le_mul_of_nonneg_right (show i≤num x p-1 by omega) (show 0≤p by omega)
      omega
    omega
  exact ⟨basic a c (by omega) (by omega),h⟩

theorem clean (l : rank t X i) (a : rank t Y j) (b : rank t Z k)
    (c : i+j≤8) (d : j+k≤8)
    (h : X.a+Y.a+Z.a=11*t+Y.u) : Check 4 t X Y Z := by
  have := l.2;have := a.2;have := b.2
  exact exactEdge a.1 l.1 b.1 (by omega) (by omega) (by omega)


variable {L : Pt} {n : Int}
def usable (t x p i : Int) := 1≤x ∧ x≤22*t ∧ 1≤p ∧ x≤i*p ∧ i≤8
theorem getRank (h : usable t x p i) : rank t (cell x p) i :=
  amount h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem charge (l : rank t L h) (s : rank t X i) (d : rank t Y j)
    (a : h+i≤8) (b : i+j=9) (c : X.a+Y.a≤i*X.u+(8-i)*Y.u)
    (link : L.a+X.a+Y.a=11*t+X.u) : Check 4 t L X Y := by
  have :=l.2;have :=s.2;have :=d.2
  by_cases e : X.k+Y.k≤8
  · exact exactEdge s.1 l.1 d.1 (by omega) (by omega) (by omega)
  have ix : X.k=i := by omega
  have m:=s.1.2.2.2.2.2.2
  refine ⟨s.1,by omega,?_⟩
  rw [Good.zero l.1 (by omega)]
  unfold tax
  rw [ix] at m ⊢
  rw [show (2:Int)*4=8 by decide]
  omega

structure Span (t A H h P J g B i : Int) : Prop where
  width : B=A+P-h
  first : usable t (11*t+h-H-A) P i
  second : usable t B (P+J-H) (9-i)
  left : 11*t-H+P≤i*P+(8-i)*(P+J-H)
  right : 11*t-H+P≤(9-i)*(P+J-H)+(i-1)*P

theorem pairSpan (r : Span t A H h P J g B i)
    (l : rank t (cell H h) k) (f : rank t (cell J g) n)
    (a : k+i≤8) (b : n+9-i≤8) :
    Check 4 t (cell H h) (cell (11*t+h-H-A) P) (cell B (P+J-H)) ∧
    Check 4 t (cell (11*t+h-H-A) P) (cell B (P+J-H)) (cell J g) := by
  have w:=r.width;have :=r.left;have :=r.right
  have :=show (8-(9-i))*P=(i-1)*P by grind
  have s:=getRank r.first;have d:=getRank r.second
  exact ⟨charge l s d a (by omega) (by simp only [cell];omega) (by simp only [cell];omega),
    (charge f d s (by omega) (by omega) (by simp only [cell];omega) (by simp only [cell];omega)).rev⟩

end E612.Yew
