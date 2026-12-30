import SorrelTotal
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

def sample (h : Int) := 2*margin0 9 (2000*h) (15400*h) h-56*(6000*h-1)*1668*h
def oldSample (h : Int) :=
  2*(flat 9 (2000*h) (15400*h) h-base (15400*h) h)-56*(6000*h-1)*1668*h

theorem calibration (h : Int) (j : 1≤h) :
    oldSample h= -3696000*h*h-3234408*h+1152 ∧
    32597904000*h*h-1030745568*h+499450≤260*sample h := by
  have a : depth 9 (2000*h) (15400*h) h=23198*h-32 := by unfold depth;omega
  have d : delta (2000*h) (15400*h) h=44578596*h-62496 := by unfold delta;rw [a];omega
  have p : max 0 (depth 9 (2000*h) (15400*h) h)=23198*h-32 := by omega
  constructor
  · unfold oldSample flat base slope
    rw [p]
    simp only [show (9:Int)≠8 by decide,show 2000*h≠16 by omega,↓reduceIte]
    grind
  have k : (2000*h-4)*(44578596*h-62496)-259≤260*W 9 (2000*h) (15400*h) h := by
    unfold W;rw [d,ite_eq_left rfl];omega
  unfold sample margin0 base;grind

theorem restored (h : Int) (j : 1≤h) : oldSample h<0 ∧ 0<sample h := by
  have :=Int.mul_nonneg (show 0≤h-1 by omega) (show 0≤h by omega)
  have :=calibration h j
  grind
end E612.Sorrel
