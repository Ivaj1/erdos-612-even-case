import Cycle
/-!
Adaptive prices with no upper bound on y.
f is centered, nondecreasing and 1/2-Lipschitz on the integral D-axis.
It may be chosen for the individual word.
-/
namespace E612.Adaptive
open Seams Bands Charges Ledger Cycle
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

structure Profile (r : Int) (f : Int → Rat) (C : Rat) : Prop where
  hr : 119≤r
  size : ∀ i, -C≤2*f i ∧ 2*f i≤C
  change : ∀ i j, i≤j → 0≤f j-f i ∧ 2*(f j-f i)≤(j:Rat)-i
  budget : 54*(r:Rat)+2*(3*(r:Rat)-1)*C≤6*((r:Rat)-6)*(r+43)/7

def hits (f : Int → Rat) (a u : Ledger.Seq) (i : Nat) : Prop :=
  f (a (i+1)-a i) - f (a (i+4)-a (i+3)) ≥
    27-(u (i+1):Rat)-u (i+2)-u (i+3)

variable {r L x y z R p q w A B : Int} {f : Int → Rat} {C : Rat}
def base (r : Int) (f : Int → Rat) (d : Int) : Rat :=
  4*(d:Rat)+4*(3*(r:Rat)-1)*f d
def capR (r A B : Int) : Rat := 3*((r:Rat)-6)*(slack r A B:Rat)/7
def priceR (r : Int) (f : Int → Rat) (A B : Int) :=
  max (-capR r A B) (min (capR r A B) (base r f (A-B)))

theorem inward (g : Profile r f C) (h : lit r A B) (a : 1≤A) (b : 1≤B)
    (l : 2*(r+43)≤slack r A B) : priceR r f A B=base r f (A-B) := by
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
  have t : -capR r A B≤base r f (A-B) ∧ base r f (A-B)≤capR r A B := by
    unfold capR base; grind
  unfold priceR; grind

theorem outer (g : Profile r f C) (A B : Int) :
    -((Mixed.reserve r B A):Rat)≤priceR r f A B ∧ priceR r f A B≤(Mixed.reserve r A B:Rat) := by
  have hr := Rat.intCast_le_intCast.mpr g.hr
  have s0 : 0≤slack r A B := by unfold slack; omega
  have := Rat.intCast_le_intCast.mpr s0
  have := Rat.intCast_le_intCast.mpr (show r*slack r A B≤Mixed.reserve r A B by
    unfold Mixed.reserve slack; omega)
  have := Rat.intCast_le_intCast.mpr (show r*slack r A B≤Mixed.reserve r B A by
    have e : room2 r A B=room2 r B A := by unfold room2; omega
    unfold Mixed.reserve slack; rw [e]; omega)
  have := Rat.mul_nonneg (show 0≤(r:Rat)-6 by grind) (show 0≤(slack r A B:Rat) by grind)
  unfold priceR capR
  grind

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
  by_cases t : p+q+w≤27
  · have c := deep (flip a) g.hr (by omega)
    rw [show slack r z R=slack r R z by unfold slack room2; omega] at c
    rw [inward g a.finish a.hR a.hz c,inward g a.start a.hx a.hL (deep a g.hr t)]
    exact e
  have b := slopes (flip a) g.hr (by omega)
  rw [show slack r z R=slack r R z by unfold slack room2; omega,
    show slack r L x=slack r x L by unfold slack room2; omega,
    show cost r w q p=cost r p q w by unfold cost; grind] at b
  have h := Rat.intCast_le_intCast.mpr (slopes a g.hr (by omega))
  have k := Rat.intCast_le_intCast.mpr b
  have l : capR r R z-capR r x L≤12*(cost r p q w:Rat) ∧
      capR r x L-capR r R z≤12*(cost r p q w:Rat) := by unfold capR; grind
  unfold priceR
  grind

variable {a u : Ledger.Seq} {n : Nat}
def covers (r : Int) (a u : Ledger.Seq) (f : Int → Rat) :=
  ∀ i, mark r a i → mark r a (i+3) → u (i+1)+u (i+2)+u (i+3)<27 → hits f a u i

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
end E612.Adaptive

