import Core
namespace E612.Center
open Seams Drift Bands Corridor
set_option maxHeartbeats 2400000
variable {r L x y z R p q w m : Int}
theorem costAtEdge (a : Step r L x y z R p q w) (s : m=p+q+w-27)
    (b : 0≤m) (hr : 71≤r) :
    bump r x L R z m q≤24*r+192 ∧ (3≤m → bump r x L R z m q=0) := by
  have := a.left
  have := a.right
  have := a.hp
  have := a.hw
  have g : Bands.slack r R z - Bands.slack r x L ≤
      max (2*(m+25-q)) (max (m+24) (2*m+51-3*q)) := by
    unfold Bands.slack room2; omega
  have j : Bands.slack r R z - Bands.slack r x L ≤ 4*m+24 := by
    by_cases h : 1≤m
    · obtain ⟨_,_,_,_,_,_,_⟩ := controls a s h
      omega
    have := (minimum_cap a).1 (by omega)
    omega
  have k := nn (show 0≤r by omega) (show 0≤4*m+24-(slack r R z-slack r x L) by omega)
  have := nn (show 0≤r-71 by omega) (show 0≤m by omega)
  have t : q≤m+25 := by omega
  unfold bump
  refine ⟨by grind,?_⟩
  intro y0
  by_cases h : 4≤m
  · have := nn (show 0≤r-71 by omega) (show 0≤m-4 by omega)
    grind
  have u : 11≤q := by
    obtain ⟨_,_,_,_,u,_,_⟩ := controls a s (by omega)
    have v := (low a s (by omega)).2.2.2
    omega
  by_cases e : q≤18
  · have := nn (show 0≤r by omega) (show 0≤34-(slack r R z-slack r x L) by omega)
    grind
  have := nn (show 0≤r by omega) (show 0≤27-(slack r R z-slack r x L) by omega)
  grind

inductive Side (r : Int) : Int → Int → Int → Int → Int → Int → Int → Prop where
  | nil (A B : Int) : Side r A B A B 0 0 0
  | cons {L x y z R p q w C H k t n : Int} (a : Step r L x y z R p q w)
      (b : 27≤p+q+w) (s : Side r R z C H k t n) :
      Side r x L C H (cost r p q w + k)
        (bump r x L R z (p+q+w-27) q+t)
        ((if bump r x L R z (p+q+w-27) q>0 then 1 else 0)+n)
theorem sideBound {A B C H k t n : Int} (hr : 71≤r) (a : Side r A B C H k t n) :
    r*slack r C H≤r*slack r A B+12*k+t ∧ t≤(24*r+192)*n := by
  induction a with
  | nil => grind
  | @cons L x y z R p q w C H k t n s b u ih =>
    have := (costAtEdge s rfl (by omega) hr).1
    unfold cost bump at *
    split <;> grind

theorem compulsory {A B C H E F I M k l s t n j v : Int} (hr : 71≤r)
    (a : Side r A B C H k t n) (b : Side r M I F E l s j)
    (center : 8*(3*(r:Rat)-1)*gain r≤(r:Rat)*slack r C H+12*(v:Rat)+r*slack r E F)
    (bad : r*slack r A B+12*(k+v+l)+r*slack r I M<0) :
    8*(3*(r:Rat)-1)*gain r < (t:Rat)+s ∧ (t:Rat)+s≤(24*(r:Rat)+192)*((n:Rat)+j) := by
  have h := sideBound hr a
  have e := sideBound hr b
  rw [show slack r I M=slack r M I by unfold slack room2; omega] at bad
  have y : slack r E F=slack r F E := by unfold slack room2; omega
  rw [y] at center
  have := Rat.intCast_le_intCast.mpr h.1
  have := Rat.intCast_le_intCast.mpr h.2
  have := Rat.intCast_le_intCast.mpr e.1
  have := Rat.intCast_le_intCast.mpr e.2
  have := Rat.intCast_lt_intCast.mpr bad
  grind
end E612.Center
