import DeltaTax
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}


theorem charge {L X Y : Pt} (l : rank t L h) (s : rank t X i) (d : rank t Y j)
    (a : h+i≤6) (b : i+j=7) (c : X.a+Y.a≤i*X.u+(6-i)*Y.u)
    (link : L.a+X.a+Y.a=8*t+X.u) : Check 3 t L X Y := by
  have :=l.2;have :=s.2;have :=d.2
  by_cases e : X.k+Y.k≤6
  · exact exactEdge s.1 l.1 d.1 (by omega) (by omega) (by omega)
  have ix : X.k=i := by omega
  have m:=s.1.2.2.2.2.2.2
  refine ⟨s.1,by omega,?_⟩
  rw [Good.zero l.1 (by omega)]
  unfold tax
  rw [ix] at m ⊢
  rw [show (2:Int)*3=6 by decide]
  omega

structure Span (t A H h P J g B i : Int) : Prop where
  width : B=A+P-h
  first : usable t (8*t+h-H-A) P i
  second : usable t B (P+J-H) (7-i)
  left : 8*t-H+P≤i*P+(6-i)*(P+J-H)
  right : 8*t-H+P≤(7-i)*(P+J-H)+(i-1)*P

theorem pairSpan (r : Span t A H h P J g B i)
    (l : rank t (cell H h) k) (f : rank t (cell J g) n)
    (a : k+i≤6) (b : n+7-i≤6) :
    Check 3 t (cell H h) (cell (8*t+h-H-A) P) (cell B (P+J-H)) ∧
    Check 3 t (cell (8*t+h-H-A) P) (cell B (P+J-H)) (cell J g) := by
  have w:=r.width;have :=r.left;have :=r.right
  have :=show (6-(7-i))*P=(i-1)*P by grind
  have s:=getRank r.first;have d:=getRank r.second
  exact ⟨charge l s d a (by omega) (by simp only [cell];omega) (by simp only [cell];omega),
    (charge f d s (by omega) (by omega) (by simp only [cell];omega) (by simp only [cell];omega)).rev⟩

end E612.Reed
