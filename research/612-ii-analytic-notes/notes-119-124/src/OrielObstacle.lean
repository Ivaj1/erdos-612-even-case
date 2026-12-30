import OrielBalance
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem shoulder (hr : 320≤r) (a : 12*r-73≤A) (u : A≤12*r-60)
    (l : r-7≤B) (h : B≤r-5) :
    price r A B=(3*r-18)*(412500*depth r A B) := by
  have f : F r A=7145424*r := by
    have :=ceiling r A
    rcases active hr A with e|e|e|e|e|e|e|e|e|e|e|e <;> omega
  have g:=ceiling r B
  have v : edge r A B=412500*depth r A B := by unfold edge depth;omega
  have n : 0≤edge r A B ∧ edge r A B≤inside r A B := by
    rw [v];unfold inside roof tilt depth;omega
  have :=Int.mul_le_mul_of_nonneg_left n.2 (show 0≤3*r-1 by omega)
  have b : (3*r-18)*edge r A B≤9900000*(A-B)+(3*r-1)*inside r A B := by grind
  unfold price positive;rw [ite_eq_left (show B≤A by omega),←v];omega

theorem obstacle (hr : 320≤r) :
    12*(price r (12*r-73) (r-5)-price r (12*r-60) (r-7)-29700000*(Harbor.cost 9 r 12 14 1))
       =29700000*(11*r-6) := by
  rw [shoulder (A:=12*r-73) (B:=r-5) hr (by omega) (by omega) (by omega) (by omega),
    shoulder (A:=12*r-60) (B:=r-7) hr (by omega) (by omega) (by omega) (by omega)]
  unfold depth Harbor.cost;grind
end E612.Oriel
