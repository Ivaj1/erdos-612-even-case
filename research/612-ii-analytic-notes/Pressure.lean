import Transit
/-!
Combining the new transport bound with an adaptive profile.
The upper and lower barriers must be reflected, since the six
sweeps in Corridor depend on the second coordinate.
-/
namespace E612.Pressure
open Seams Charges Ledger Cycle Corridor
open Adaptive (base covers hits)
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
structure Profile (r : Int) (f : Int → Rat) (C : Rat) : Prop extends Insert.Shape f C where
  hr : 320≤r
  budget : 54*(r:Rat)+2*(3*(r:Rat)-1)*C≤3*((r:Rat)-6)*(floorV r:Rat)/700
variable {r L x y z R p q w A B : Int} {f : Int → Rat} {C : Rat}
def capR (r A B : Int) : Rat := 3*((r:Rat)-6)*(wall r A B:Rat)/700
def priceR (r : Int) (f : Int → Rat) (A B : Int) :=
  max (-capR r B A) (min (capR r A B) (base r f (A-B)))

theorem inward (g : Profile r f C) (h : lit r A B) (a : 1≤A) (b : 1≤B)
    (l : floorV r≤wall r A B) (u : floorV r≤wall r B A) :
    priceR r f A B=base r f (A-B) := by
  have hr := Rat.intCast_le_intCast.mpr g.hr
  have h1 := Rat.intCast_le_intCast.mpr
    (show -(27*r)≤2*(A-B) by unfold lit at h; omega)
  have h2 := Rat.intCast_le_intCast.mpr
    (show 2*(A-B)≤27*r by unfold lit at h; omega)
  have j := g.budget
  have k := g.size (A-B)
  have x := Rat.mul_le_mul_of_nonneg_left k.1 (show 0≤3*(r:Rat)-1 by grind)
  have y := Rat.mul_le_mul_of_nonneg_left k.2 (show 0≤3*(r:Rat)-1 by grind)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr l)
    (show 0≤(r:Rat)-6 by grind)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr u)
    (show 0≤(r:Rat)-6 by grind)
  have t : -capR r B A≤base r f (A-B) ∧ base r f (A-B)≤capR r A B := by
    unfold capR base; grind
  unfold priceR; grind

theorem width (hr : 320≤r) (A B : Int) : 0≤capR r A B ∧ capR r A B≤(Mixed.reserve r A B:Rat) := by
  have := Rat.intCast_le_intCast.mpr hr
  have := Rat.intCast_le_intCast.mpr (show r*Bands.slack r A B≤Mixed.reserve r A B by
    unfold Mixed.reserve Bands.slack; omega)
  have h := Rat.intCast_le_intCast.mpr (rangeL r A B).2.2
  have w := Rat.intCast_le_intCast.mpr (show 0≤wall r A B by unfold wall; omega)
  have := Rat.mul_nonneg (show 0≤(r:Rat)-6 by grind) (show 0≤(wall r A B:Rat) by grind)
  have := Rat.mul_le_mul_of_nonneg_left h (show 0≤(r:Rat) by grind)
  unfold capR; grind

theorem outer (g : Profile r f C) (A B : Int) :
    -((Mixed.reserve r B A):Rat)≤priceR r f A B ∧ priceR r f A B≤(Mixed.reserve r A B:Rat) := by
  have := width g.hr A B
  have := width g.hr B A
  unfold priceR; grind

def active (p q w x L R z r : Int) : Prop :=
  28≤p+q+w ∨ (p+q+w=27 ∧ q=14 ∧ (12*r-28<x+L ∨ 12*r-28<R+z))

theorem payWall (a : Step r L x y z R p q w) (hr : 320≤r) (s : active p q w x L R z r) :
    capR r R z-capR r x L≤12*(cost r p q w:Rat) := by
  have h : (r-6)*(wall r R z-wall r x L)≤2800*cost r p q w := by
    rcases s with t|⟨t,j,l⟩
    · exact Corridor.paid a hr t
    subst q
    have := a.left
    have := a.right
    have := a.hp
    have := a.hw
    have := Int.mul_le_mul_of_nonneg_left (move14 a hr t (by omega)) (show 0≤r-6 by omega)
    unfold cost; rw [t]; grind
  have := Rat.intCast_le_intCast.mpr h
  unfold capR; grind

-- The lower estimate on the level is symmetric even though the level is not.
theorem both (a : Step r L x y z R p q w) (hr : 320≤r)
    (s : ¬active p q w x L R z r) :
    floorV r≤wall r x L ∧ floorV r≤wall r L x := by
  unfold active at s
  have lo : p+q+w≤27 := by omega
  have v : p+q+w<27 ∨ q≠14 ∨ x+L≤12*r-28 := by omega
  have h : floorV r≤4*Corridor.outer r x L-125*depth r x L := by
    exact innerBound a hr lo v
  have e : Corridor.outer r x L=Corridor.outer r L x ∧ depth r x L=depth r L x := by
    unfold Corridor.outer depth; omega
  have := (rangeL r x L).1
  have := (rangeL r L x).1
  unfold wall; omega

theorem gap (a : Step r L x y z R p q w) (g : Profile r f C)
    (u : p+q+w<27 → f (x-L)-f (R-z)≥27-(p:Rat)-q-w) :
    f (R-z)-f (x-L)≤(p:Rat)+q+w-27 := by
  have hl := a.left
  have hd := a.right
  have k := (sum_pair a).1
  by_cases h : p+q+w<27
  · have := u h; grind
  by_cases j : R-z≤x-L
  · have := (g.change _ _ j).1
    have := Rat.intCast_le_intCast.mpr (show 27≤p+q+w by omega)
    grind
  have := (g.change _ _ (show x-L≤R-z by omega)).2
  have e : R-z-(x-L)≤2*(p+q+w-27) := by
    by_cases l : q≤8
    · have := lowCap a l; omega
    omega
  have := Rat.intCast_le_intCast.mpr e
  grind

theorem move (a : Step r L x y z R p q w) (g : Profile r f C)
    (u : p+q+w<27 → f (x-L)-f (R-z)≥27-(p:Rat)-q-w) :
    priceR r f R z-priceR r f x L≤12*(cost r p q w:Rat) := by
  have hr := Rat.intCast_le_intCast.mpr g.hr
  have hl := congrArg (fun i : Int => (i:Rat)) a.left
  have hd := congrArg (fun i : Int => (i:Rat)) a.right
  have := Rat.mul_le_mul_of_nonneg_left (gap a g u) (show 0≤3*(r:Rat)-1 by grind)
  have e : base r f (R-z)-base r f (x-L)≤12*(cost r p q w:Rat) := by
    unfold base cost; grind
  have k : active w q p z R L x r ↔ active p q w x L R z r := by unfold active; omega
  by_cases t : active p q w x L R z r
  · have := payWall a g.hr t
    have c := payWall (flip a) g.hr (k.mpr t)
    rw [show cost r w q p=cost r p q w by unfold cost; grind] at c
    unfold priceR; grind
  obtain ⟨v,w'⟩ := both a g.hr t
  obtain ⟨v',w''⟩ := both (flip a) g.hr (by rw [k]; exact t)
  rw [inward g a.start a.hx a.hL v w',inward g a.finish a.hR a.hz w'' v']
  exact e

variable {a u : Ledger.Seq} {n : Nat}
theorem covered (s : Word r a u) (g : Profile r f C) (j : covers r a u f) :
    Covered r a u (fun A B => -priceR r f A B) := by
  constructor
  · intro A B _ _ _
    have := outer g A B
    grind
  intro i l t
  have j1 := pair s i
  have k := pair s (i+1)
  have h1 := s.triple i
  have h2 := s.triple (i+1)
  have h3 := s.triple (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3 k
  have v : Step r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) :=
    ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),h2,
      by omega,by omega,j1,by grind,l,t⟩
  have := move v g (j i l t)
  grind

theorem mean (s : Word r a u) (g : Profile r f C) (j : covers r a u f)
    (d : Period n a) (c : Period n u) :
    (n:Rat)*9*r≤Cycle.sum n (widths a) := from_price s (covered s g j) d c

theorem unavoidable (s : Word r a u) (d : Period n a) (c : Period n u)
    (bad : Cycle.sum n (widths a)<(n:Rat)*9*r) (g : Profile r f C) :
    ∃ i, mark r a i ∧ mark r a (i+3) ∧ u (i+1)+u (i+2)+u (i+3)<27 ∧
      ¬hits f a u i := by
  have t : ¬covers r a u f := by intro j; have := mean s g j d c; grind
  unfold covers at t
  simp only [Classical.not_forall] at t
  obtain ⟨i,l,v,h,w⟩ := t
  exact ⟨i,l,v,h,w⟩
end E612.Pressure
