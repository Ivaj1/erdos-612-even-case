import Corridor
namespace E612.Corridor
open Seams
set_option maxHeartbeats 5500000
set_option linter.unusedVariables false
variable {r A B L x y z R p q w m : Int}

def loss (m q j : Int) := max 0 ((13-j)*m+339-25*j-(27-j)*q)
def sumLoss (m q : Int) :=
  40*loss m q 1+16*loss m q 2+9*loss m q 3+5*loss m q 4+3*loss m q 5+2*loss m q 6
def limit (m q : Int) := if q≤15 then 2800*m else 2700*m

theorem controls (a : Step r L x y z R p q w) (h : m=p+q+w-27) (lo : 1≤m) :
    7≤q ∧ q≤m+25 ∧ (m≤1 → 12≤q) ∧ (m≤2 → 11≤q) ∧
    (m≤3 → 10≤q) ∧ (m≤5 → 9≤q) ∧ (m≤6 → 8≤q) := by
  have hp := a.hp
  have hw := a.hw
  have hr := a.hr
  obtain ⟨k,t,v,s⟩ := sum_pair a
  have b := (minimum_cap a).2
  have c := shoulder_cap a
  have d := lowCap a
  refine ⟨k,by omega,by omega,by omega,?_,by omega,?_⟩
  · intro j
    by_cases e : q=9
    · subst q
      have u := nn (show 0≤21-p-w by omega) v
      grind
    omega
  intro j
  by_cases e : q=7
  · subst q
    have u := nn (show 0≤26-p-w by omega) v
    grind
  omega

-- The decrease of any one ramp on a paid step is bounded even if
-- the jump crosses several regions of the piecewise linear function.
theorem change (a : Step r L x y z R p q w) (h : m=p+q+w-27)
    (j : Int) (l : 1≤j) (u : j≤6) :
    ramp r x L j-ramp r R z j≤max 0 (w-p)+loss m q j := by
  have hl := a.left
  have hd := a.right
  have hw := a.hw
  have t : phase r x L j-phase r R z j≤(13-j)*m+339-25*j-(27-j)*q := by
    have := nn (show 0≤w-1 by omega) (show 0≤12-2*j by omega)
    have := congrArg (fun i => j*i) hl
    have := congrArg (fun i => j*i) hd
    have := congrArg (fun i => j*i) h
    unfold phase; grind
  have g : depth r x L-depth r R z≤max 0 (w-p) := by unfold depth; omega
  unfold ramp loss; omega

theorem score (m q : Int) (lo : 1≤m)
    (a : 7≤q ∧ q≤m+25 ∧ (m≤1 → 12≤q) ∧ (m≤2 → 11≤q) ∧
    (m≤3 → 10≤q) ∧ (m≤5 → 9≤q) ∧ (m≤6 → 8≤q)) :
    let d := m+25-q
    let v := limit m q
    let c := sumLoss m q
    200*d≤v ∧ 108*(m+24)≤v ∧ 108*(2*m+51-3*q)≤v ∧
      150*d+c≤v ∧ 108*(m+24)-50*d+c≤v ∧ 108*(2*m+51-3*q)-50*d+c≤v := by
  dsimp only
  unfold sumLoss loss limit
  split <;> omega

theorem wall_step (a : Step r L x y z R p q w) (h : m=p+q+w-27) (lo : 1≤m) :
    wall r R z-wall r x L≤limit m q := by
  obtain ⟨l1,l2,l3,b1,b2,b3⟩ := score m q lo (controls a h lo)
  have hl := a.left
  have hd := a.right
  have hp := a.hp
  have hw := a.hw
  have g : 0≤limit m q := by unfold limit; split <;> omega
  have t : 4*(outer r R z-outer r x L)≤limit m q ∧
      4*(outer r R z-outer r x L)-50*(p-w)+75*max 0 (w-p)+sumLoss m q≤limit m q := by
    unfold outer; omega
  suffices b : level r R z-level r x L≤limit m q by unfold wall; omega
  by_cases e : depth r x L=0
  · have := rangeL r x L
    have := rangeL r R z
    omega
  have s : p-w≤depth r R z-depth r x L := by unfold depth at *; omega
  have := change a h 1 (by decide) (by decide)
  have := change a h 2 (by decide) (by decide)
  have := change a h 3 (by decide) (by decide)
  have := change a h 4 (by decide) (by decide)
  have := change a h 5 (by decide) (by decide)
  have := change a h 6 (by decide) (by decide)
  unfold sumLoss at t
  unfold level; omega

theorem paid (a : Step r L x y z R p q w) (hr : 320≤r) (h : 28≤p+q+w) :
    (r-6)*(wall r R z-wall r x L)≤2800*cost r p q w := by
  have hp := a.hp
  have hw := a.hw
  have t := Int.mul_le_mul_of_nonneg_left (wall_step a rfl (by omega)) (show 0≤r-6 by omega)
  unfold cost
  unfold limit at t
  split at t
  · grind
  have := nn (show 0≤r-320 by omega) (show 0≤p+q+w-28 by omega)
  grind
end E612.Corridor
