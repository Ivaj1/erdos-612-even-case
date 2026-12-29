import ReachSlope
namespace E612.Reach
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}


theorem slack (s : Jump r L x y z R p q w) (v : Position r x L p q w k A B)
    (hr : 500≤r) (h : p+q+w≤27) :
    (q:Rat)*A≤(p:Rat)*(A+B+2*q-27)+11/500 := by
  have := spill s v hr
  have := Rat.intCast_le_intCast.mpr (cushion s h);grind

theorem ceiling (s : Jump r L x y z R p q w) (v : Position r x L p q w k A B)
    (hr : 500≤r) (h : p+q+w≤27) :
    ((q:Rat)-p-w)*(A+B)≤((p:Rat)+w)*(2*q-27)+22/500 ∧
    ((q:Rat)-p-w)*A≤(p:Rat)*(2*q-27)+22/500 := by
  have h1 := slack s v hr h
  have h2 := slack (undo s) (reflect s v) hr (by omega)
  have l:=enough s.toWindow (by omega);unfold legal at l
  have p1:=s.hp;have w1:=s.hw
  have q0:=Rat.intCast_le_intCast.mpr (show 1≤q by omega)
  have p0:=Rat.intCast_le_intCast.mpr (show 1≤p by omega)
  have e:=Rat.intCast_le_intCast.mpr (show 1≤q-w by omega)
  have : (0:Rat)<q := by grind
  have la:=Rat.mul_le_mul_of_nonneg_left h1 (show 0≤(q:Rat)-w by grind)
  have lb:=Rat.mul_le_mul_of_nonneg_left h2 (show 0≤(p:Rat) by grind)
  have w0:=Rat.intCast_le_intCast.mpr w1
  have p2:=Rat.intCast_le_intCast.mpr (show p≤q by omega)
  constructor
  · grind
  apply Rat.le_of_mul_le_mul_left _ (show 0<(q:Rat) by grind)
  have t:=Rat.intCast_le_intCast.mpr (show 1≤q-p-w by omega)
  grind

theorem bounds (s : Jump r L x y z R p q w) (v : Position r x L p q w k A B)
    (hr : 500≤r) (h : p+q+w≤27) :
    A+B≤261/20 ∧ (p+q+w<27 → A+B≤17/2 ∧ A≤38/5) := by
  have l:=enough s.toWindow (by omega);unfold legal at l
  have p1:=s.hp;have w1:=s.hw
  have hx:= (ceiling s v hr h)
  have hz : (0:Rat)<q-(p:Rat)-w := by
    have := Rat.intCast_le_intCast.mpr (show 1≤q-p-w by omega)
    grind
  have J : 500*((p+w)*(2*q-27))+22≤6525*(q-p-w) ∧
      (p+q+w<27 → 500*((p+w)*(2*q-27))+22≤4250*(q-p-w) ∧
       500*(p*(2*q-27))+22≤3800*(q-p-w)) := by
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  constructor
  · have := Rat.intCast_le_intCast.mpr J.1
    apply Rat.le_of_mul_le_mul_left _ hz;grind
  intro e
  have := Rat.intCast_le_intCast.mpr (J.2 e).1
  have := Rat.intCast_le_intCast.mpr (J.2 e).2
  constructor <;> apply Rat.le_of_mul_le_mul_left _ hz <;> grind
end E612.Reach
