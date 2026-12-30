import ElmEnds
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

def nextT (r t : Int) := t + 4*r-2
def inc (r : Int) := (4*r-2)*(3*r-1)
def delta (r m : Int) := (2*r-1-2*m)*(3*r-1)

theorem boost {a b c d U V : Int} (h : bound r t a b i)
    (l : c=a+U) (e : d=b+V) (f : 0≤U) (g : U≤2*inc r) (k : 0≤V) (s : U≤i*V) :
    bound r (nextT r t) c d i := by
  unfold bound at *
  unfold inc at g
  unfold nextT
  obtain ⟨a0,a1,b0,b1,i0⟩:=h
  rw [l,e,Int.mul_add i]
  have eq : (t+4*r-2)*(3*r-1)=t*(3*r-1)+(4*r-2)*(3*r-1) := by grind
  rw [eq];omega

theorem keep (a : 5≤r) (g : bound r t h 1 h) : bound r (nextT r t) h 1 h := by
  have p : 0≤inc r:=Int.mul_nonneg (by omega) (by omega)
  apply boost (U:=0) (V:=0) g <;> (try simp) <;> omega

theorem basicStep {c d b a : Int} (hr : 5≤r) (g : bound r t a b i)
    (hi : 1≤i) (hj : i≤2*r) (l : c=a+(2*i-1)*(3*r-1))
    (e : d=b+2*(3*r-1)) : bound r (nextT r t) c d i := by
  have z : 0≤3*r-1:=by omega
  apply boost g l e
  · exact Int.mul_nonneg (by omega) z
  · rw [inc,←Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (by omega) z
  · omega
  · rw [←Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (by omega) z

theorem liftStep (hr : 5≤r) (hm : 0≤m) (hb : m+1≤r-2)
    (s : Step r t A B h j (r+m+1) p) :
    Step r (nextT r t) (A+delta r (m+1)) (B+delta r (m+1)) h j (r+m+1) (p+2*(3*r-1)) := by
  refine ⟨keep hr s.h0,keep hr s.h1,?_,?_,?_,?_,s.li,s.ri,?_,?_⟩
  · apply basicStep hr s.la (by omega) (by omega)
    · unfold nextT delta;grind
    · rfl
  · apply basicStep hr s.lb (by omega) (by omega)
    · unfold nextT delta;grind
    · rfl
  · apply basicStep hr s.ra (by omega) (by omega)
    · unfold delta;grind
    · omega
  · apply basicStep hr s.rb (by omega) (by omega)
    · unfold delta;grind
    · omega
  · have :=s.payL
    unfold nextT
    grind
  · have :=s.payR
    unfold nextT
    grind
end E612.Elm
