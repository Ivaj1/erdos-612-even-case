import Payment
import Gate
namespace E612.Sector
open Seams Drift
set_option maxHeartbeats 4000000
variable {r L x y z R p q w M m : Int}

def balance (r x L : Int) :=
  r*(370*Bands.slack r x L-12*(406*r-score r x L))-1480*(x-L)+4*(406*r-score r x L)

theorem narrow (hr : 71≤r) (hx : 1≤x) (hb : 1≤L) (s : lit r x L) (u : balance r x L<0) :
    9*r<x ∧ L<2*r := by
  unfold lit at s
  apply Classical.byContradiction
  intro k
  have g : x≤9*r ∨ 2*r≤L := by omega
  let A := 370*Bands.slack r x L-12*(406*r-score r x L)
  have h : 16100≤A := by
    unfold A Bands.slack room2 score axis bend
    omega
  have b : -325*r≤406*r-score r x L := by unfold score axis bend; omega
  have z : x-L≤10*r := by omega
  have v := nn (show 0≤r by omega) (show 0≤A-16100 by omega)
  unfold A at v
  unfold balance at u
  grind

theorem baseline (hr : 71≤r) (hx : 1≤x) (hb : 1≤L) (s : lit r x L)
    (h : 0≤M) (k : x+L≤13*r-67+14*M) :
    4*(x-L)≤r*Bands.slack r x L+4*(3*r-1)*M := by
  unfold lit at s
  by_cases u : 5≤M
  · have := nn (show 0≤M-5 by omega) (show 0≤3*r-1 by omega)
    have := nn (show 0≤r by omega) (show 0≤Bands.slack r x L by unfold Bands.slack; omega)
    grind
  have b : 54≤Bands.slack r x L := by unfold Bands.slack room2; omega
  have := nn (show 0≤r by omega) (show 0≤Bands.slack r x L-54 by omega)
  have := nn h (show 0≤3*r-1 by omega)
  grind

theorem decreases (s : Step r L x y z R p q w) (b : 1≤p+q+w-27) :
    x+L≤R+z+14*(p+q+w-27) := by
  have := s.left
  have := s.right
  have := s.hw
  have := (sum_pair s).1
  have := (minimum_cap s).2
  omega

inductive Flank (r : Int) : Int → Int → Int → Int → Int → Prop where
  | done (x L : Int) : Flank r x L x L 0
  | step {L x y z R p q w u v m : Int} (a : Step r L x y z R p q w)
      (b : 1≤p+q+w-27) (t : Flank r R z u v m) :
      Flank r x L u v (p+q+w-27+m)

theorem flankBound {u v : Int} (hr : 71≤r) (h : Flank r x L u v M) :
    0≤M ∧ x+L≤u+v+14*M ∧ score r x L≤score r u v+370*M := by
  induction h with
  | done => omega
  | step a b _ ih =>
    have g := localCharge a rfl hr
    have k := decreases a b
    unfold due fall at g
    omega

theorem available {u v : Int} (hr : 71≤r) (hx : 1≤x) (hb : 1≤L) (s : lit r x L)
    (fl : Flank r x L u v M) (a : Step r v u y z R p q w)
    (b : p+q+w≤27) (pay : 0≤balance r x L) :
    4*(3*r-1)*gap r u v + 1480*(x-L) ≤
      370*r*Bands.slack r x L+1480*(3*r-1)*M := by
  obtain ⟨i,j,k⟩ := flankBound hr fl
  have l := sum67 a b hr
  have bs := baseline hr hx hb s i (by omega)
  by_cases h : score r u v≤406*r
  · have := nn (show 0≤3*r-1 by omega) (show 0≤score r u v+370*M-score r x L by omega)
    rw [show gap r u v=406*r-score r u v by unfold gap; omega]
    unfold balance at pay
    grind
  rw [show gap r u v=0 by unfold gap; omega]
  grind
end E612.Sector
