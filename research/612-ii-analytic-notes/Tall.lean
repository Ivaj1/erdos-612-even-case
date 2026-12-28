import Pressure
/-! The height 19r-32, using the larger pressure budget. -/
namespace E612.Tall
open Seams Cycle Ledger
open Bands (Sorted sweep total width lip tracks)
open E612.Insert (Shape charge Request fill grows)
open Adaptive (hits covers)
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
-- Negative steps of type q=15 have 1<=p<=10; for q=16, 1<=p<=9.
def a15 (r p : Int) := 300*(2*p-11)*(3*r-6)+1200*(15-p)-22800-
  4*max 0 (2*p-7)*(5*r-1090)
def w15 (r p : Int) := 22800+4*(max 0 (15-2*p)+max 0 (2*p-7))*(5*r-1090)
def a16 (r p : Int) := 200*(2*p-10)*(5*r-7)+1200*(16-p)-26400-
  5*max 0 (p-2)*(10*r-1520)
def w16 (r p : Int) := 26400+5*(max 0 (8-p)+max 0 (p-2))*(10*r-1520)
def count (r : Int) : Nat := if 320≤r then 10 else 0

variable {r L x y z R p q v : Int}
theorem geometry15 (hr : 320≤r) : Sorted (a15 r) (w15 r) (count r) := by
  intro p h k
  by_cases u : r≥320
  · have := nn (show 0≤5*r-1090 by omega)
      (show 0≤max 0 (15-2*p)+max 0 (2*p-7) by omega)
    have : p≤10 := by simp [count,u] at k; exact k
    have := nn (show 0≤5*r-1090 by omega)
      (show 0≤15-(max 0 (15-2*p)+max 0 (2*(p+1)-7)) by omega)
    unfold a15 w15
    grind
  simp [count,u] at k
  omega
theorem geometry16 (hr : 320≤r) : Sorted (a16 r) (w16 r) 9 := by
  intro p h k
  have := nn (show 0≤10*r-1520 by omega)
      (show 0≤max 0 (8-p)+max 0 (p-2) by omega)
  have := nn (show 0≤10*r-1520 by omega)
      (show 0≤8-(max 0 (8-p)+max 0 ((p+1)-2)) by omega)
  unfold a16 w16
  grind

def flux (r D : Int) :=
  22*sweep (a15 r) (w15 r) (1200*D) (count r)+19*sweep (a16 r) (w16 r) (1200*D) 9
def budget (r : Int) := 22*total (w15 r) (count r)+19*total (w16 r) 9
abbrev N : Int := 501600

theorem flux_size (hr : 320≤r) (D : Int) : 0≤flux r D ∧ flux r D≤budget r := by
  have := width (geometry15 hr) (1200*D)
  have := width (geometry16 hr) (1200*D)
  unfold budget flux; omega

theorem flux_lip (hr : 320≤r) (h : d≤e) :
    0≤flux r e-flux r d ∧ flux r e-flux r d≤49200*(e-d) := by
  have := lip (geometry15 hr) (show 1200*d≤1200*e by omega)
  have := lip (geometry16 hr) (show 1200*d≤1200*e by omega)
  unfold flux; omega

theorem types (hr0 : 320≤r) (a : Step r L x y z R p q v) (y0 : y≤19*r-32)
    (m : p+q+v<27) :
    p+q+v=26 ∧ ((q=15 ∧ 320≤r) ∨ (q=16 ∧ 320≤r)) := by
  obtain ⟨_,_,hK,hS⟩ := sum_pair a
  have ht := a.triple
  have hq := (minimum_cap a).1 (by omega)
  have hr := a.hr
  have hp := a.hp
  have hv := a.hw
  have t : 80*r+10*q≤10*(x+z) := by omega
  have u := nn (show 0≤26-q-p-v by omega) hK
  have s : (2*q-26)*(x+z)≤(26-q)*((2*q-27)*r+9-q) := by grind
  have k : q=15 ∨ q=16 := by
    by_cases e : 17≤q
    · have := nn (show 0≤2*q-26 by omega) (show 0≤10*(x+z)-(80*r+10*q) by omega)
      have := nn (show 0≤26-q by omega) (show 0≤q-9 by omega)
      have := nn (show 0≤2*q-26 by omega) (show 0≤q by omega)
      have := nn (nn (show 0≤q-17 by omega) (show 0≤20*q-290 by omega)) (show 0≤r by omega)
      grind
    by_cases e1 : q=14
    · subst q; omega
    omega
  have b : p+q+v=26 := by
    by_cases low : p+q+v≤25
    · have := nn (show 0≤25-q-p-v by omega) hK
      have s' : (2*q-25)*(x+z)≤(25-q)*((2*q-27)*r+9-q) := by grind
      rcases k with k|k <;> subst q <;> omega
    omega
  rcases k with k|k <;> subst q <;> omega

theorem band15 (a : Step r L x y z R p 15 v) (y0 : y≤19*r-32)
    (m : p+15+v=26) :
    a15 r p≤1200*(R-z) ∧ 1200*(x-L)≤a15 r p+w15 r p := by
  have ht := a.triple
  have hl := a.left
  have hd := a.right
  have u := a.first
  have t := a.last
  obtain ⟨_,_,_,s⟩ := sum_pair a
  rw [show p+v=11 by omega] at s
  have l : 0≤11*(3*r-6)-4*(x+z) := by omega
  have h : 5*(11*(3*r-6)-4*(x+z))≤5*r-1090 := by omega
  have le (i : Int) : 5*i*(11*(3*r-6)-4*(x+z))≤max 0 i*(5*r-1090) := by
    have := nn (show 0≤max 0 i-i by omega) l
    have := nn (show 0≤max 0 i by omega) (show 0≤5*r-1090-5*(11*(3*r-6)-4*(x+z)) by omega)
    grind
  have := le (2*p-7)
  have := le (15-2*p)
  have := congrArg (fun i => i*p) ht
  have := congrArg (fun i => i*v) ht
  have v0 : v=11-p := by omega
  subst v
  unfold a15 w15; grind

theorem band16 (a : Step r L x y z R p 16 v) (y0 : y≤19*r-32)
    (m : p+16+v=26) :
    a16 r p≤1200*(R-z) ∧ 1200*(x-L)≤a16 r p+w16 r p := by
  have ht := a.triple
  have hl := a.left
  have hd := a.right
  have u := a.first
  have t := a.last
  obtain ⟨_,_,_,s⟩ := sum_pair a
  rw [show p+v=10 by omega] at s
  have l : 0≤10*(5*r-7)-6*(x+z) := by omega
  have h : 5*(10*(5*r-7)-6*(x+z))≤10*r-1520 := by omega
  have le (i : Int) : 5*i*(10*(5*r-7)-6*(x+z))≤max 0 i*(10*r-1520) := by
    have := nn (show 0≤max 0 i-i by omega) l
    have := nn (show 0≤max 0 i by omega) (show 0≤10*r-1520-5*(10*(5*r-7)-6*(x+z)) by omega)
    grind
  have := le (p-2)
  have := le (8-p)
  have := congrArg (fun i => i*p) ht
  have := congrArg (fun i => i*v) ht
  have v0 : v=10-p := by omega
  subst v
  unfold a16 w16; grind

theorem catchStep (hr0 : 320≤r) (a : Step r L x y z R p q v) (y0 : y≤19*r-32)
    (m : p+q+v<27) :
    p+q+v=26 ∧ N≤flux r (x-L)-flux r (R-z) := by
  have hl := a.left
  have hd := a.right
  have hp := a.hp
  have hv := a.hw
  obtain ⟨j,k⟩ := types hr0 a y0 m
  refine ⟨j,?_⟩
  have hr : 320≤r := by omega
  have d : 1200*(R-z)≤1200*(x-L) := by omega
  have u := lip (geometry15 hr) d
  have t := lip (geometry16 hr) d
  unfold flux N
  rcases k with ⟨e,b⟩|⟨e,b⟩
  · subst q
    obtain ⟨l,h⟩ := band15 a y0 j
    have k : p≤count r := by simp [count,b]; omega
    have := tracks (geometry15 hr) d hp k l h
    omega
  subst q
  obtain ⟨l,h⟩ := band16 a y0 j
  have := tracks (geometry16 hr) d hp (by omega) l h
  omega

theorem length15 (r : Int) : total (w15 r) 10=228000+392*(5*r-1090) := by
  simp only [total,w15]
  grind
theorem length16 (r : Int) : total (w16 r) 9=237600+280*(10*r-1520) := by
  simp only [total,w16]
  grind

def bill (r : Int) := (budget r:Rat)/501600
def seed (r i : Int) := ((flux r i:Rat)-(budget r:Rat)/2)/501600

theorem start (hr : 320≤r) : Shape (seed r) (bill r) := by
  constructor
  · intro i
    have := Rat.intCast_le_intCast.mpr (flux_size hr i).1
    have := Rat.intCast_le_intCast.mpr (flux_size hr i).2
    unfold seed bill; grind
  intro i k l
  have := Rat.intCast_le_intCast.mpr (flux_lip hr l).1
  have := Rat.intCast_le_intCast.mpr (flux_lip hr l).2
  have := Rat.intCast_le_intCast.mpr l
  unfold seed; grind

variable {a u : Ledger.Seq} {n : Nat}
def enough (r : Int) (a u : Ledger.Seq) (l : List Request) :=
  ∀ i, mark r a i → mark r a (i+3) → u (i+1)+u (i+2)+u (i+3)<27 →
    19*r-32<a (i+2) →
    ∃ j ∈ l, a (i+4)-a (i+3)≤j.lo ∧ j.hi≤a (i+1)-a i ∧
      27-(u (i+1):Rat)-u (i+2)-u (i+3)≤j.e

theorem project (hr : 320≤r) (s : Word r a u) (t : enough r a u l) (g : Shape f C)
    (v : grows (seed r) f) (j : ∀ z ∈ l, z.e≤f z.hi-f z.lo) :
    covers r a u f := by
  intro i b c neg
  have j1 := pair s i
  have k := pair s (i+1)
  have h1 := s.triple i
  have h2 := s.triple (i+1)
  have h3 := s.triple (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3 k
  have win : Step r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) :=
    ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),h2,
      by omega,by omega,j1,by grind,b,c⟩
  unfold hits
  by_cases low : a (i+2)≤19*r-32
  · obtain ⟨q,w⟩ := catchStep hr win low neg
    have := (minimum_cap win).1 (by omega)
    have := v (a (i+4)-a (i+3)) (a (i+1)-a i) (by omega)
    have := Rat.intCast_le_intCast.mpr w
    have := congrArg (fun m : Int => (m:Rat)) q
    unfold seed N at *
    grind
  obtain ⟨m,y,o,p,d⟩ := t i b c neg (by omega)
  have := j m y
  have := (g.change _ _ o).1
  have := (g.change _ _ p).1
  grind


theorem funding (hr : 320≤r) :
    54*(r:Rat)+2*(3*(r:Rat)-1)*bill r ≤ 3*((r:Rat)-6)*(Corridor.floorV r:Rat)/700 := by
  have := Rat.intCast_le_intCast.mpr hr
  have := Endpoint.sq ((r:Rat)-320)
  unfold bill budget Corridor.floorV
  rw [show count r=10 by simp [count,hr],length15,length16]
  grind

theorem required (s : Word r a u) (hr : 320≤r) (d : Period n a) (c : Period n u)
    (bad : Cycle.sum n (widths a)<(n:Rat)*9*r) (l : List Request) (t : enough r a u l) :
    3*((r:Rat)-6)*(Corridor.floorV r:Rat)/700 < 54*(r:Rat)+2*(3*(r:Rat)-1)*(bill r+charge l) := by
  by_cases b : 54*(r:Rat)+2*(3*(r:Rat)-1)*(bill r+charge l)≤3*((r:Rat)-6)*(Corridor.floorV r:Rat)/700
  · obtain ⟨f,g,v,j⟩ := fill (start hr) l
    have p : Pressure.Profile r f (bill r+charge l) := ⟨g,hr,b⟩
    have := Pressure.mean s p (project hr s t g v j) d c
    grind
  grind

theorem forced (s : Word r a u) (hr : 320≤r) (d : Period n a) (c : Period n u)
    (bad : Cycle.sum n (widths a)<(n:Rat)*9*r) :
    ∃ i, mark r a i ∧ mark r a (i+3) ∧ u (i+1)+u (i+2)+u (i+3)<27 ∧
      19*r-32<a (i+2) := by
  have t : ¬enough r a u [] := by
    intro j
    have h := required s hr d c bad [] j
    have := funding hr
    rw [Insert.charge,Rat.add_zero] at h
    grind
  unfold enough at t
  simp only [Classical.not_forall] at t
  obtain ⟨i,l,v,h,w,_⟩ := t
  exact ⟨i,l,v,h,w⟩
end E612.Tall
