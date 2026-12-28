import Insert
/-!
State dependent transport at multiplier 9. The six ramps are the
sweeps of the zero steps with q = 14 and p > w. All coordinates,
weights and movement bounds in this file are integral.
-/
namespace E612.Corridor
open Seams
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {r A B L x y z R p q w : Int}

def outer (r A B : Int) :=
  min (50*(14*r-24-A-B))
    (min (27*(27*r-39-2*A-B)) (27*(27*r-39-A-2*B)))
def depth (r A B : Int) := max 0 (13*r+32-A-B)
def phase (r A B j : Int) :=
  14*B-j*(A+B+r-5)+13*r-65-A-B+(13-j)*(1+j)
def ramp (r A B j : Int) := min (depth r A B) (max 0 (phase r A B j))
def level (r A B : Int) :=
  4*outer r A B-50*depth r A B-40*ramp r A B 1-16*ramp r A B 2-
    9*ramp r A B 3-5*ramp r A B 4-3*ramp r A B 5-2*ramp r A B 6
def wall (r A B : Int) := max 0 (level r A B)
def floorV (r : Int) := 275*r-6700

theorem rangeR (r A B j : Int) : 0≤ramp r A B j ∧ ramp r A B j≤depth r A B := by
  unfold ramp depth; omega
theorem rangeL (r A B : Int) :
    4*outer r A B-125*depth r A B≤level r A B ∧
    level r A B≤4*outer r A B ∧
    wall r A B≤108*Bands.slack r A B := by
  have := rangeR r A B 1
  have := rangeR r A B 2
  have := rangeR r A B 3
  have := rangeR r A B 4
  have := rangeR r A B 5
  have := rangeR r A B 6
  have k : 0≤depth r A B := by unfold depth; omega
  have h : 4*outer r A B≤108*Bands.slack r A B := by
    unfold outer Bands.slack room2; omega
  have z : 0≤Bands.slack r A B := by unfold Bands.slack; omega
  unfold wall level; omega

theorem face14 (a : Step r L x y z R p 14 w) (m : p+14+w=27) :
    outer r x L=50*(14*r-24-x-L) ∧ x+L≤13*r-67 := by
  have t := a.triple
  have b := a.first
  have c := a.last
  have hl := a.left
  have hp := a.hp
  have hw := a.hw
  have hr := a.hr
  obtain ⟨_,_,k,v⟩ := sum_pair a
  rw [show p+w=13 by omega] at v
  have := nn (show 0≤12-p by omega) k
  have := nn (show 0≤12-w by omega) k
  have := congrArg (fun i => i*p) t
  have := congrArg (fun i => i*w) t
  have g : 14*x≤12*(x+z+r-5) ∧ 14*z≤12*(x+z+r-5) := by grind
  unfold outer; omega

theorem innerBound (a : Step r L x y z R p q w) (hr : 320≤r) (m : p+q+w≤27)
    (s : p+q+w<27 ∨ q≠14 ∨ x+L≤12*r-28) :
    floorV r≤4*outer r x L-125*depth r x L := by
  have k := (minimum_cap a).1 m
  have hl := a.left
  have hp := a.hp
  have hw := a.hw
  have hL := a.hL
  have hx := a.hx
  unfold floorV
  by_cases low : p+q+w<27
  · have := peak a low
    unfold outer depth; omega
  have eq : p+q+w=27 := by omega
  by_cases j : q=14
  · subst q
    have := face14 a eq
    unfold depth; omega
  by_cases t : q=15
  · subst q
    have := zero15 a eq rfl
    have := zero15 (flip a) (by omega) rfl
    have hd := a.right
    have hz := a.hz
    have hR := a.hR
    unfold outer depth; omega
  have := zero16 a eq (by omega)
  unfold outer depth; omega

-- The payment of the shallower q = 14 steps uses the fact that the
-- entire chord lies in its own interval of the phase coordinate.
theorem span (a : Step r L x y z R p 14 w) (m : p+14+w=27) :
    0≤phase r x L w ∧ phase r R z w≤depth r R z ∧
    phase r R z w-phase r x L w=(w+1)*(27-2*w) := by
  have u := a.first
  have v := a.last
  have hl := a.left
  have hd := a.right
  have h := a.triple
  have hp := a.hp
  have hw := a.hw
  have := congrArg (fun i => p*i) h
  have := congrArg (fun i => w*i) h
  have := congrArg (fun i => w*i) hl
  have := congrArg (fun i => w*i) hd
  have u0 : 0≤(12-w)*(12-w) := sq _
  have low : 0≤w-1 := by omega
  have up : 0≤12-w := by omega
  have p0 : p=13-w := by omega
  subst p
  unfold phase depth
  have := nn low up
  have := show 0≤(w-6)*(w-7) from by
    by_cases k : w≤6
    · have := nn (show 0≤6-w by omega) (show 0≤7-w by omega)
      grind
    exact nn (by omega) (by omega)
  grind

theorem sweep (a : Step r L x y z R p 14 w) (hr : 320≤r) (m : p+14+w=27)
    (near : 12*r-40≤x+L) (j : Int) (l : 1≤j) (u : j≤6) :
    (w<j → 0≤ramp r R z j-ramp r x L j) ∧
    (w=j → ramp r R z j-ramp r x L j=(w+1)*(27-2*w)) ∧
    (j<w → ramp r R z j-ramp r x L j=13-2*w) := by
  obtain ⟨b,c,d⟩ := span a m
  have k := (face14 a m).2
  have k' := (face14 (flip a) (by omega)).2
  have hl := a.left
  have hd := a.right
  have hp := a.hp
  have hw := a.hw
  have t : depth r R z-depth r x L=13-2*w := by unfold depth; omega
  have step : phase r R z j-phase r x L j=14*(w+1)+(j+1)*(13-2*w) := by
    have := congrArg (fun i => j*i) hl
    have := congrArg (fun i => j*i) hd
    have := congrArg (fun i => j*i) m
    unfold phase; grind
  have a1 : 0≤(w+1)*(27-2*w) := nn (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · intro g
    have := nn (show 0≤j+1 by omega) (show 0≤13-2*w by omega)
    have e : phase r x L j≤phase r R z j := by grind
    unfold ramp; omega
  · intro h
    subst j
    have := nn (show 0≤w+1 by omega) (show 0≤27-2*w by omega)
    have z0 : (w+1)*(27-2*w)≥13-2*w := by
      have := nn (show 0≤w by omega) (show 0≤27-2*w by omega)
      grind
    unfold ramp; omega
  intro h
  have v : 0≤(13-j)*(1+j) := nn (by omega) (by omega)
  have b0 : (13-w)*(1+w)≤49 := by have := sq (w-6); grind
  have s1 : phase r x L j≥depth r x L := by
    have := nn (show 0≤w-j-1 by omega) (show 0≤x+L+r-5 by omega)
    unfold phase at b ⊢
    unfold depth; grind
  have s2 : phase r R z j≥depth r R z := by
    have := nn (show 0≤w-j-1 by omega) (show 0≤R+z+r-5 by omega)
    have h0 : 0≤phase r R z w := by omega
    unfold phase at h0 ⊢
    unfold depth; grind
  unfold ramp; omega

theorem move14 (a : Step r L x y z R p 14 w) (hr : 320≤r) (m : p+14+w=27)
    (near : 12*r-40≤x+L) :
    wall r R z-wall r x L≤-50 := by
  have s1 := sweep a hr m near 1 (by decide) (by decide)
  have s2 := sweep a hr m near 2 (by decide) (by decide)
  have s3 := sweep a hr m near 3 (by decide) (by decide)
  have s4 := sweep a hr m near 4 (by decide) (by decide)
  have s5 := sweep a hr m near 5 (by decide) (by decide)
  have s6 := sweep a hr m near 6 (by decide) (by decide)
  have hl := a.left
  have hd := a.right
  have hw := a.hw
  have hp := a.hp
  have j := face14 a m
  have k := face14 (flip a) (by omega)
  have o : outer r z R=outer r R z := by unfold outer; omega
  have d : depth r R z-depth r x L=13-2*w := by unfold depth; omega
  have high : 50≤level r x L := by
    have b := (rangeL r x L).1
    unfold depth at b; omega
  have t : level r R z-level r x L≤-50 := by
    unfold level
    have u : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ 7≤w := by omega
    rcases u with e|e|e|e|e|e|e
    all_goals first | (subst w; omega) | omega
  unfold wall; omega
