import Transit
/-!
Transport along arbitrary marked paths at t=9. Four times the two
oriented coordinates is integral. The ramp estimate is independent
of the rank and of all finite atlas data.
-/
namespace E612.Drift
open Seams Corridor
set_option maxHeartbeats 5000000
variable {r L x y z R p q w A B C H m e : Int}
def bend (r B : Int) :=
  min (26*B) (min (16*B+10*r) (min (11*B+20*r) (8*B+29*r)))
def J (r A B : Int) := 4*A+bend r B
def leave (r A B C H : Int) := max 0 (J r A B-J r C H)
def tax (r A B C H m : Int) :=
  max 0 (leave r A B C H+leave r H C B A+22*max 0 (C-H-(A-B))-52*max 0 m)
def bump (r A B C H m q : Int) :=
  max 0 (r*(Bands.slack r C H-Bands.slack r A B)-12*(r*m+9-q))

theorem shadow (a : Step r L x y z R p q w) (s : p+q+w≤27) :
    x≤p*r ∧ z≤w*r ∧ x+z≤(p+w)*r ∧
    (q-p)*x≤p*(L+(2*q-27)*r+9-p) := by
  obtain ⟨_,_,k,v⟩ := sum_pair a
  have hq := (minimum_cap a).1 s
  have hl := a.left
  have u := a.first
  have t := a.triple
  have j := a.last
  have hr := a.hr
  have hp := a.hp
  have hw := a.hw
  have b := nn (show 0≤27-q-p-w by omega) (show 0≤r by omega)
  have h : x+z≤(p+w)*r := by
    apply Classical.byContradiction
    intro g
    have := Int.mul_pos (show 0<q-p-w by omega) (show 0<x+z-(p+w)*r by omega)
    have := nn (show 0≤p+w by omega) (show 0≤(q-p-w)*r-((2*q-27)*r+9-q) by grind)
    grind
  have l : y≥q*r := by grind
  have := nn (show 0≤p by omega) (show 0≤y-q*r by omega)
  have := nn (show 0≤w by omega) (show 0≤y-q*r by omega)
  have := congrArg (fun i => p*i) hl
  have := congrArg (fun i => p*i) t
  have j1 : x≤p*r := by
    apply Classical.byContradiction
    intro g
    have := Int.mul_pos (show 0<q by omega) (show 0<x-p*r by omega)
    grind
  have j2 : z≤w*r := by
    apply Classical.byContradiction
    intro g
    have := Int.mul_pos (show 0<q by omega) (show 0<z-w*r by omega)
    grind
  exact ⟨j1,j2,h,by grind⟩

theorem advance (a : Step r L x y z R p q w) (s : p+q+w≤27) :
    J r x L≤J r R z := by
  have hq := (minimum_cap a).1 s
  have l := a.left
  have d := a.right
  have hp := a.hp
  have hw := a.hw
  have hr := a.hr
  obtain ⟨_,b,_⟩ := shadow a s
  unfold J bend
  by_cases h : 4≤w
  · omega
  have : w=1 ∨ w=2 ∨ w=3 := by omega
  rcases this with i|i|i <;> subst w <;> omega

theorem free (a : Step r L x y z R p q w) (s : p+q+w≤27) :
    tax r x L R z (p+q+w-27)=0 := by
  have := advance a s
  have := advance (flip a) (by omega)
  have := (minimum_cap a).1 s
  have := a.left
  have := a.right
  unfold tax leave; omega

def loss (a b : Int) := max 0 (max (4*a-8*b) (4*a-26*b))

theorem change (a : Step r L x y z R p q w) :
    leave r x L R z≤loss (q-w) (q-p) := by
  have := a.left
  have := a.right
  unfold leave J bend loss
  omega

theorem major (a : Step r L x y z R p q w) (s : m=p+q+w-27) (b : 1≤m) :
    tax r x L R z m ≤
    max 0 (loss (q-w) (q-p)+loss (q-p) (q-w)+22*max 0 (m-3*(q-9))-52*m) := by
  have := change a
  have := change (flip a)
  have := a.left
  have := a.right
  unfold tax; omega

theorem cheap (a : Step r L x y z R p q w) (s : m=p+q+w-27) (b : 1≤m)
    (u : 14≤q ∨ (q=13 ∧ (m≥2 ∨ (2≤p ∧ 2≤w))) ∨
      (q=12 ∧ m≥4) ∨ (q=11 ∧ m≥6)) :
    tax r x L R z m=0 := by
  have g := major a s b
  have h : 0≤tax r x L R z m := by unfold tax; omega
  have := a.hp
  have := a.hw
  unfold loss at g
  omega

theorem limited (a : Step r L x y z R p q w) (s : m=p+q+w-27) :
    tax r x L R z m≤278 := by
  by_cases b : m≤0
  · rw [s,free a (by omega)]; omega
  have g := major a s (by omega)
  have := a.hp
  have := a.hw
  have hr := a.hr
  obtain ⟨h,t,k,v⟩ := sum_pair a
  have f : q=7 → 79≤m := by
    intro l
    subst q
    by_cases u : 79≤m
    · exact u
    have := nn (show 0≤98-p-w by omega) k
    grind
  have j : q=8 → 19≤m := by
    intro l
    subst q
    by_cases u : 19≤m
    · exact u
    have := nn (show 0≤37-p-w by omega) k
    grind
  unfold loss at g
  omega

theorem outerCost (a : Step r L x y z R p q w) (s : m=p+q+w-27)
    (b : 1≤m) (hr : 231≤r) :
    bump r x L R z m q≤17*r ∧ (3≤m → bump r x L R z m q=0) := by
  have := a.left
  have := a.right
  have := a.hp
  have := a.hw
  obtain ⟨l,t,u,v,w3,w5,w6⟩ := controls a s b
  have g : Bands.slack r R z - Bands.slack r x L ≤
      max (2*(m+25-q)) (max (m+24) (2*m+51-3*q)) := by
    unfold Bands.slack room2; omega
  have j : Bands.slack r R z - Bands.slack r x L ≤ 4*m+24 := by omega
  have := nn (show 0≤r by omega) (show 0≤4*m+24-(Bands.slack r R z-Bands.slack r x L) by omega)
  have := nn (show 0≤r-231 by omega) (show 0≤m-1 by omega)
  unfold bump
  refine ⟨by grind,?_⟩
  intro z0
  have w4 : m=3 → 11≤q := by
    intro m3
    by_cases e : q=10
    · subst q
      obtain ⟨_,t0,k0,v0⟩ := sum_pair a
      have := nn (show 0≤20-p-w by omega) k0
      grind
    omega
  have := nn (show 0≤r by omega) (show 0≤11*m+1-(Bands.slack r R z-Bands.slack r x L) by omega)
  have := nn (show 0≤r-231 by omega) (show 0≤m-3 by omega)
  grind
end E612.Drift
