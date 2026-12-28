import Adaptive
/-!
A finite list of extra requirements on the D-axis. New intervals
may overlap old ones and a single requirement can serve many windows.
Each insertion preserves all earlier lower bounds on increments.
-/
namespace E612.Insert
open Seams Bands Cycle Ledger Adaptive
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false

structure Request where
  lo : Int
  hi : Int
  e : Rat
  pos : 0≤e
  len : 2*e≤(hi:Rat)-lo

def charge : List Request → Rat
  | [] => 0
  | j::l => j.e+charge l

structure Shape (f : Int → Rat) (C : Rat) : Prop where
  size : ∀ i, -C≤2*f i ∧ 2*f i≤C
  change : ∀ i j, i≤j → 0≤f j-f i ∧ 2*(f j-f i)≤(j:Rat)-i

def grows (f g : Int → Rat) := ∀ i j : Int, i≤j → f j-f i≤g j-g i

variable {r i k : Int} {f : Int → Rat} {C : Rat}
def h (f : Int → Rat) (j : Request) (i : Int) :=
  ((i:Rat)-j.lo)/2 - (f i - f j.lo)
def plus (f : Int → Rat) (j : Request) (i : Int) :=
  f i + min j.e (max 0 (h f j i)) - j.e/2

theorem rise (s : Shape f C) (j : Request) (t : i≤k) :
    f k-f i≤plus f j k-plus f j i ∧ 2*(plus f j k-plus f j i)≤(k:Rat)-i := by
  have := s.change i k t
  have := j.pos
  have a : h f j i≤h f j k := by unfold h; grind
  have b : min j.e (max 0 (h f j i))≤min j.e (max 0 (h f j k)) ∧
      min j.e (max 0 (h f j k))-min j.e (max 0 (h f j i))≤h f j k-h f j i := by grind
  have w : h f j k-h f j i=((k:Rat)-i)/2-(f k-f i) := by unfold h; grind
  unfold plus
  grind

theorem pay (s : Shape f C) (j : Request) : j.e≤plus f j j.hi-plus f j j.lo := by
  have := j.len
  have := j.pos
  have v : j.lo≤j.hi := Rat.intCast_le_intCast.mp (by grind)
  have := s.change j.lo j.hi v
  unfold plus h; grind

theorem insert (s : Shape f C) (j : Request) :
    Shape (plus f j) (C+j.e) ∧ grows f (plus f j) := by
  refine ⟨⟨?_,?_⟩,fun _ _ a => (rise s j a).1⟩
  · intro i
    have := s.size i
    have := j.pos
    unfold plus; grind
  intro i k t
  have := s.change i k t
  have := rise s j t
  grind

theorem fill (s : Shape f C) (l : List Request) :
    ∃ g, Shape g (C+charge l) ∧ grows f g ∧ ∀ j ∈ l, j.e≤g j.hi-g j.lo := by
  induction l with
  | nil =>
    refine ⟨f,?_,fun _ _ _ => by grind,by simp⟩
    rw [charge,Rat.add_zero]; exact s
  | cons j l ih =>
    obtain ⟨g,k,b,w⟩ := ih
    obtain ⟨m,o⟩ := insert k j
    refine ⟨plus g j,?_,?_,?_⟩
    · rw [charge,show C+(j.e+charge l)=C+charge l+j.e by grind]
      exact m
    · intro i n t
      exact Rat.le_trans (b _ _ t) (o _ _ t)
    intro a j0
    rcases List.mem_cons.mp j0 with v|v
    · subst a; exact pay k j
    have : a.lo≤a.hi := by
      have := a.len
      have := a.pos
      exact Rat.intCast_le_intCast.mp (by grind)
    exact Rat.le_trans (w _ v) (o _ _ this)

-- Normalized length of the two families of intervals from Bands.
def bill (r : Int) := (budget r:Rat)/501600
def seed (r i : Int) := ((flux r i:Rat)-(budget r:Rat)/2)/501600

theorem start (hr : 119≤r) : Shape (seed r) (bill r) := by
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
    189*r-90<10*a (i+2) →
    ∃ j ∈ l, a (i+4)-a (i+3)≤j.lo ∧ j.hi≤a (i+1)-a i ∧
      27-(u (i+1):Rat)-u (i+2)-u (i+3)≤j.e

theorem project (s : Word r a u) (t : enough r a u l) (g : Shape f C)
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
  by_cases low : 10*a (i+2)≤189*r-90
  · obtain ⟨q,w⟩ := catchStep win low neg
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

theorem required (s : Word r a u) (hr : 119≤r) (d : Period n a) (c : Period n u)
    (bad : Cycle.sum n (widths a)<(n:Rat)*9*r) (l : List Request) (t : enough r a u l) :
    6*((r:Rat)-6)*(r+43)/7 < 54*(r:Rat)+2*(3*(r:Rat)-1)*(bill r+charge l) := by
  by_cases b : 54*(r:Rat)+2*(3*(r:Rat)-1)*(bill r+charge l)≤6*((r:Rat)-6)*(r+43)/7
  · obtain ⟨f,g,v,j⟩ := fill (start hr) l
    have p : Profile r f (bill r+charge l) := ⟨hr,g.size,g.change,b⟩
    have := Adaptive.mean s p (project s t g v j) d c
    grind
  grind
end E612.Insert

