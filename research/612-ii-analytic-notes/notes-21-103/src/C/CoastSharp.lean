import CoastHull
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} 

theorem corners :
    big 6254 100000 163753 6250 99989 16 12 1 = true ∧
    big 14405 115200 140402 14400 115191 16 11 2 = true ∧
    big 6307 113400 150302 6300 113390 18 11 1 = true := by decide

theorem realCorners :
    Jump 10000 6254 100000 163753 6250 99989 16 12 1 ∧
    Jump 10000 14405 115200 140402 14400 115191 16 11 2 ∧
    Jump 10000 6307 113400 150302 6300 113390 18 11 1 := by
  refine ⟨?_,?_,?_⟩ <;> constructor <;> try unfold full
  all_goals try constructor <;> try unfold mark
  all_goals decide

theorem sharp {a b K : Int} :
    (∀ {r L x y z R p q w}, Jump r L x y z R p q w → 29≤p+q+w → ¬tip p q w →
      a*(p-w)+b*(2*q-p-w)≤K*(p+q+w-27)) ↔ slopes a b K ∧ slopes (-a) b K := by
  constructor
  · intro e
    obtain ⟨s,_,u,v,o,l⟩ := actual
    obtain ⟨t,f,_⟩ := realCorners
    have := e s (by decide) (by unfold tip;omega)
    have := e (undo s) (by decide) (by unfold tip;omega)
    have := e t (by decide) (by unfold tip;omega)
    have := e (undo t) (by decide) (by unfold tip;omega)
    have := e f (by decide) (by unfold tip;omega)
    have := e (undo f) (by decide) (by unfold tip;omega)
    have := e u (by decide) (by unfold tip;omega)
    have := e (undo u) (by decide) (by unfold tip;omega)
    have := e v (by decide) (by unfold tip;omega)
    have := e (undo v) (by decide) (by unfold tip;omega)
    have := e o (by decide) (by unfold tip;omega)
    have := e (undo o) (by decide) (by unfold tip;omega)
    have := e l (by decide) (by unfold tip;omega)
    have := e (undo l) (by decide) (by unfold tip;omega)
    unfold slopes
    simp only [Int.reduceSub,Int.reduceAdd,Int.reduceMul] at *
    omega
  intro h r L x y z R p q w s e g
  exact supporting (newHull s e g) h.1 h.2

theorem priceLimit {a b K : Int} (s : slopes a b K) :
    5*(16*a+4*b)≤12*K := by
  unfold slopes at s;omega

theorem achieved : slopes 1 (-1) 5 ∧ slopes (-1) (-1) 5 ∧
    5*(16*1+4*(-1))=(12*5:Int) := by unfold slopes;omega
end E612.Coast
