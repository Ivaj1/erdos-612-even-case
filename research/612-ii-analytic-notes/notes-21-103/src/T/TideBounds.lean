import TideCurve
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

def bound (r A B : Int) : Prop :=
  (A+B≤13*r-67 ∧ A≤6*(r-3+B)) ∨
  (A+B≤12*r-28 ∧ 4*A≤11*(3*r-2+B)) ∨
  (A+B≤11*r-21 ∧ 3*A≤5*(5*r-1+B))

theorem sides (s : Step r L x y z R p q w) (u : p+q+w≤27) :
    bound r x L := by
  obtain ⟨a,b,c⟩ := lowTotal s u
  have hr:=s.hr;have hp:=s.hp;have hw:=s.hw
  have hl:=s.hL;have hz:=s.hz;have hx:=s.hx
  have l:=s.left;have h:=s.first;have t:=s.triple
  have m : q*(x+z)≤(27-q)*(2*r*q-y) := by
    have f := s.last
    have v : 0≤2*r*q-y := by
      by_cases g : 2*r*q-y<0
      · have := Int.mul_pos hp (show 0<y-2*r*q by omega)
        have := Int.mul_pos s.hq hx;grind
      omega
    have := Int.mul_nonneg (show 0≤27-q-p-w by omega) v
    grind
  have g : 14*r≤q*r := Int.mul_le_mul_of_nonneg_right a (by omega)
  have j := s.right;have :=s.hR
  have f := Int.mul_nonneg (show 0≤26-q-p by omega)
    (show 0≤x+L+2*(q*r)-27*r+9-p-(26-q) by omega)
  have last : q*x≤(26-q)*(x+L+(2*q-27)*r+9-(26-q)) := by
    have := congrArg (fun n => p*n) t;have := congrArg (fun n => p*n) l;grind
  unfold bound
  rcases (show (q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25) by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem gate (hr : 16≤r) (hb : 1≤B) (d : bound r A B) :
    1800*H r A B - 12*max 0 (T r A B) ≥ (if 18≤r then 270000 else 252000) ∧
    27000*H r A B - 24000*(A-B) - 188*max 0 (T r A B) +
       (if 18≤r then 270000 else 252000)*(r-16)≥0 := by
  unfold H T wall bound at *
  split <;> grind (branches := 4000)

theorem inactive (hr : 16≤r) (hb : 1≤B) (d : bound r A B) :
    wedge r A B=face r A B := by
  obtain ⟨g,h⟩ := gate hr hb d
  have := Int.mul_le_mul_of_nonneg_left g (show 0≤r-16 by omega)
  have := Int.mul_le_mul_of_nonneg_left (show shade r A B≤max 0 (T r A B) by unfold shade;omega)
      (show 0≤3*r-1 by omega)
  have := Int.mul_le_mul_of_nonneg_left (show H r A B≤max 0 (H r A B) by omega)
      (show 0≤r-1 by omega)
  unfold wedge reserve face
  apply Int.min_eq_left;grind

end E612.Tide
