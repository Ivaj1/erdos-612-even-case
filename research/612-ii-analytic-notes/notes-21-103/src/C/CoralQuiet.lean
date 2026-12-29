import CoralFace
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem leftMax (s : Step r L x y z R p q w) (a : p≤k) :
    q*x≤k*(2*r*q-y) := by
  have v : 0≤2*r*q-y := by
    have :=s.first;have :=Int.mul_pos s.hq s.hx
    by_cases h : 0≤2*r*q-y
    · exact h
    have :=Int.mul_pos s.hp (show 0<y-2*r*q by omega);grind
  have :=Int.mul_le_mul_of_nonneg_right a v
  have :=s.first;grind

theorem frontMax (s : Step r L x y z R p q w) (a : p≤k) (b : 14≤q) (c : k≤12) :
    q*x≤k*(x+L+(2*q-27)*r+9-k) := by
  have t:=s.triple;have v:=s.left;have hr:=s.hr;have hL:=s.hL
  have e:=Int.mul_le_mul_of_nonneg_right (show 0≤2*q-28 by omega) (show 0≤r by omega)
  have g : (2*q-27)*r=(2*q-28)*r+r := by grind
  have :=congrArg (fun u=> p*u) (show y=27*r-9+p-x-L by omega)
  have :=Int.mul_nonneg (show 0≤k-p by omega)
    (show 0≤x+L+(2*q-27)*r+9-p-k by
      have :=s.hx
      have :=s.hp
      omega)
  have :=s.first
  grind

theorem quietLocation (s : Step r L x y z R p q w) (m : p+q+w≤27) :
    (q=14 ∧ x≤6*r+6*L-18) ∨ (q=15 ∧ 4*x≤33*r+11*L-22) ∨
    (16≤q ∧ 3*x≤25*r+5*L-5) := by
  have h:=lowTotal s m;have :=s.hp;have :=s.hw;have :=s.hL;have :=s.hr
  have z:=frontMax (k:=26-q) s (by omega) h.1 (by omega)
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem quiet (s : Step r L x y z R p q w) (m : p+q+w≤27) :
    shell r x L≤shell r R z := by
  have h:=lowTotal s m;have :=s.hp;have :=s.hw;have :=s.hL
  have :=s.right;have :=s.left
  have d3 : V3 r x L≤V3 r R z := by
    have d : X3 x L≤X3 R z := by unfold X3;omega
    have :=drop3 (f3 r) (f2 r) (f1 r) (X3 x L) (X3 R z)
    unfold V3;omega
  rcases quietLocation s m with ⟨eq,u⟩|⟨eq,u⟩|⟨eq,u⟩
  · rw [face3 (by omega) u];unfold shell;omega
  · have :=face2 (by omega) u
    have d : X2 x L≤X2 R z := by unfold X2;omega
    have d2 : V2 r x L≤V2 r R z := by unfold V2;have :=mono2 (b:=f2 r) (c:=f1 r) d;omega
    unfold shell;omega
  have :=face1 (by omega) u
  have d : X2 x L≤X2 R z := by unfold X2;omega
  have d2 : V2 r x L≤V2 r R z := by unfold V2;have :=mono2 (b:=f2 r) (c:=f1 r) d;omega
  have d : X1 x L≤X1 R z := by unfold X1;omega
  have d1 : V1 r x L≤V1 r R z := by unfold V1;have :=mono1 (c:=f1 r) d;omega
  unfold shell;omega
end E612.Coral
