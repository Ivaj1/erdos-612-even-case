import Sector
import Reach
namespace E612.Sector
open Seams Drift
set_option maxHeartbeats 4000000
variable {r L x y z R p q w m : Int}
def gap (r x L : Int) := max 0 (406*r-score r x L)
def secure (r x L : Int) := r*(370*Bands.slack r x L-12*gap r x L)≥1480*(x-L)
theorem sum67 (a : Step r L x y z R p q w) (s : p+q+w≤27) (hr : 71≤r) :
    x+L≤13*r-67 := by
  have h := (minimum_cap a).1 s
  have := a.hp
  have := a.hw
  have := a.left
  have u := (shadow a s).2.2.1
  by_cases g : p+w≤12
  · have := nn (show 0≤12-p-w by omega) (show 0≤r by omega)
    grind
  have eq : p+w=13 := by omega
  have eq' : q=14 := by omega
  have v := (sum_pair a).2.2.2
  rw [eq,eq'] at v
  omega

theorem linear (hr : 71≤r) (u : x+L≤13*r-67) (f : L≤x)
    (v : b840 r (x+L)≤840*L) (hL : 1≤L) :
    (80≤r ∧ x-L≤11*r ∧ 16280≤370*Bands.slack r x L-12*gap r x L) ∨
    (r≤79 ∧ 5*(x-L)≤52*r ∧ 15392≤370*Bands.slack r x L-12*gap r x L) := by
  have hx : x≤12*r := by unfold b840 at v; omega
  have dx : x-L≤11*r ∧ (r≤79 → 5*(x-L)≤52*r) := by unfold b840 at v; omega
  have z : 0≤b840 r (x+L) ∧ b840 r (x+L)≤840*r := by unfold b840; omega
  have b : 840*(27*r-2*(x+L)-48)+b840 r (x+L) ≤ 840*Bands.slack r x L := by
    unfold Bands.slack room2; omega
  have c : 840*20*(x+L)+110*b840 r (x+L)≤840*(20*x+5*bend r L) := by
    unfold bend; omega
  by_cases t : 80≤r
  · left; refine ⟨t,dx.1,?_⟩
    unfold gap score axis
    unfold b840 at *
    omega
  right; refine ⟨by omega,dx.2 (by omega),?_⟩
  unfold gap score axis
  unfold b840 at *
  omega

theorem gate (a : Step r L x y z R p q w) (s : p+q+w≤27) (hr : 71≤r)
    (f : L≤x) : secure r x L := by
  have v := (line a s).2.1
  obtain k|k := linear hr (sum67 a s hr) f v a.hL
  · have := nn (show 0≤r by omega) (show 0≤370*Bands.slack r x L-12*gap r x L-16280 by omega)
    unfold secure
    grind
  · have := nn (show 0≤r by omega) (show 0≤370*Bands.slack r x L-12*gap r x L-15392 by omega)
    unfold secure
    grind
end E612.Sector
