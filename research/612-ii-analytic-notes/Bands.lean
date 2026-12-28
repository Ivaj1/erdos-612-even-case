import Seams
/-!
A two-family price for paths with 10*y <= 189*r - 90.
D is projected onto the displacement intervals of possible negative
steps. A sweep is the length already traversed in a family of intervals.
All length computations are exact integers, in units of 1/1200.
-/
namespace E612.Bands
open Seams
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false

def ramp (lo w d : Int) : Int := max 0 (min w (d-lo))
def sweep (lo w : Int → Int) (d : Int) : Nat → Int
  | 0 => 0
  | n+1 => sweep lo w d n + ramp (lo (n+1)) (w (n+1)) d

def total (w : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => total w n + w (n+1)

def Sorted (lo w : Int → Int) (n : Nat) : Prop :=
  ∀ p : Int, 1≤p → p≤n → 0≤w p ∧ lo p+w p≤lo (p+1)

variable {lo w : Int → Int} {n : Nat} {d e : Int}
theorem decrease (a : Sorted lo w (n+1)) : Sorted lo w n := by
  intro p l h; exact a p l (by omega)

theorem width (a : Sorted lo w n) (u : Int) :
    0≤sweep lo w u n ∧ sweep lo w u n≤total w n := by
  induction n with
  | zero => simp [sweep,total]
  | succ n ih =>
    have := ih (decrease a)
    have := (a (n+1) (by omega) (by omega)).1
    rw [sweep,total]
    unfold ramp
    omega

theorem variation (a : Sorted lo w n) (u : d≤e) :
    0≤sweep lo w e n-sweep lo w d n ∧
    sweep lo w e n-sweep lo w d n≤min e (lo (n+1))-min d (lo (n+1)) := by
  induction n with
  | zero => simp [sweep]; omega
  | succ n ih =>
    have := ih (decrease a)
    have := a (n+1) (by omega) (by omega)
    rw [sweep,sweep]
    simp only [Int.natCast_succ]
    unfold ramp
    omega

theorem lip (a : Sorted lo w n) (u : d≤e) :
    0≤sweep lo w e n-sweep lo w d n ∧
    sweep lo w e n-sweep lo w d n≤e-d := by
  have := variation a u
  omega

theorem tracks (a : Sorted lo w n) (u : d≤e) {p : Int} (h : 1≤p) (k : p≤n)
    (b : lo p≤d) (c : e≤lo p+w p) :
    e-d≤sweep lo w e n-sweep lo w d n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := lip (decrease a) u
    rw [sweep,sweep]
    unfold ramp
    by_cases t : p=n+1
    · subst p; omega
    have := ih (decrease a) (by omega)
    omega

-- Negative steps of type q=15 have 1<=p<=10; for q=16, 1<=p<=9.
def a15 (r p : Int) := 300*(2*p-11)*(3*r-6)+1200*(15-p)-22800-
  4*max 0 (2*p-7)*(3*r-630)
def w15 (r p : Int) := 22800+4*(max 0 (15-2*p)+max 0 (2*p-7))*(3*r-630)
def a16 (r p : Int) := 200*(2*p-10)*(5*r-7)+1200*(16-p)-26400-
  5*max 0 (p-2)*(7*r-830)
def w16 (r p : Int) := 26400+5*(max 0 (8-p)+max 0 (p-2))*(7*r-830)
def count (r : Int) : Nat := if 210≤r then 10 else 0

variable {r L x y z R p q v : Int}
theorem geometry15 (hr : 119≤r) : Sorted (a15 r) (w15 r) (count r) := by
  intro p h k
  by_cases u : r≥210
  · have := nn (show 0≤3*r-630 by omega)
      (show 0≤max 0 (15-2*p)+max 0 (2*p-7) by omega)
    have : p≤10 := by simp [count,u] at k; exact k
    have := nn (show 0≤3*r-630 by omega)
      (show 0≤15-(max 0 (15-2*p)+max 0 (2*(p+1)-7)) by omega)
    unfold a15 w15
    grind
  simp [count,u] at k
  omega
theorem geometry16 (hr : 119≤r) : Sorted (a16 r) (w16 r) 9 := by
  intro p h k
  have := nn (show 0≤7*r-830 by omega)
      (show 0≤max 0 (8-p)+max 0 (p-2) by omega)
  have := nn (show 0≤7*r-830 by omega)
      (show 0≤8-(max 0 (8-p)+max 0 ((p+1)-2)) by omega)
  unfold a16 w16
  grind

def flux (r D : Int) :=
  22*sweep (a15 r) (w15 r) (1200*D) (count r)+19*sweep (a16 r) (w16 r) (1200*D) 9
def budget (r : Int) := 22*total (w15 r) (count r)+19*total (w16 r) 9
abbrev N : Int := 501600

theorem flux_size (hr : 119≤r) (D : Int) : 0≤flux r D ∧ flux r D≤budget r := by
  have := width (geometry15 hr) (1200*D)
  have := width (geometry16 hr) (1200*D)
  unfold budget flux; omega

theorem flux_lip (hr : 119≤r) (h : d≤e) :
    0≤flux r e-flux r d ∧ flux r e-flux r d≤49200*(e-d) := by
  have := lip (geometry15 hr) (show 1200*d≤1200*e by omega)
  have := lip (geometry16 hr) (show 1200*d≤1200*e by omega)
  unfold flux; omega

theorem types (a : Step r L x y z R p q v) (y0 : 10*y≤189*r-90)
    (m : p+q+v<27) :
    p+q+v=26 ∧ ((q=15 ∧ 210≤r) ∨ (q=16 ∧ 119≤r)) := by
  obtain ⟨_,_,hK,hS⟩ := sum_pair a
  have ht := a.triple
  have hq := (minimum_cap a).1 (by omega)
  have hr := a.hr
  have hp := a.hp
  have hv := a.hw
  have t : 81*r+10*q≤10*(x+z) := by omega
  have u := nn (show 0≤26-q-p-v by omega) hK
  have s : (2*q-26)*(x+z)≤(26-q)*((2*q-27)*r+9-q) := by grind
  have k : q=15 ∨ q=16 := by
    by_cases e : 17≤q
    · have := nn (show 0≤2*q-26 by omega) (show 0≤10*(x+z)-(81*r+10*q) by omega)
      have := nn (show 0≤26-q by omega) (show 0≤q-9 by omega)
      have := nn (show 0≤2*q-26 by omega) (show 0≤q by omega)
      have := nn (nn (show 0≤q-17 by omega) (show 0≤20*q-288 by omega)) (show 0≤r by omega)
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

theorem band15 (a : Step r L x y z R p 15 v) (y0 : 10*y≤189*r-90)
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
  have h : 5*(11*(3*r-6)-4*(x+z))≤3*r-630 := by omega
  have le (i : Int) : 5*i*(11*(3*r-6)-4*(x+z))≤max 0 i*(3*r-630) := by
    have := nn (show 0≤max 0 i-i by omega) l
    have := nn (show 0≤max 0 i by omega) (show 0≤3*r-630-5*(11*(3*r-6)-4*(x+z)) by omega)
    grind
  have := le (2*p-7)
  have := le (15-2*p)
  have := congrArg (fun i => i*p) ht
  have := congrArg (fun i => i*v) ht
  have v0 : v=11-p := by omega
  subst v
  unfold a15 w15; grind

theorem band16 (a : Step r L x y z R p 16 v) (y0 : 10*y≤189*r-90)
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
  have h : 5*(10*(5*r-7)-6*(x+z))≤7*r-830 := by omega
  have le (i : Int) : 5*i*(10*(5*r-7)-6*(x+z))≤max 0 i*(7*r-830) := by
    have := nn (show 0≤max 0 i-i by omega) l
    have := nn (show 0≤max 0 i by omega) (show 0≤7*r-830-5*(10*(5*r-7)-6*(x+z)) by omega)
    grind
  have := le (p-2)
  have := le (8-p)
  have := congrArg (fun i => i*p) ht
  have := congrArg (fun i => i*v) ht
  have v0 : v=10-p := by omega
  subst v
  unfold a16 w16; grind

theorem catchStep (a : Step r L x y z R p q v) (y0 : 10*y≤189*r-90)
    (m : p+q+v<27) :
    p+q+v=26 ∧ N≤flux r (x-L)-flux r (R-z) := by
  have hl := a.left
  have hd := a.right
  have hp := a.hp
  have hv := a.hw
  obtain ⟨j,k⟩ := types a y0 m
  refine ⟨j,?_⟩
  have hr : 119≤r := by omega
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

theorem length15 (r : Int) : total (w15 r) 10=228000+392*(3*r-630) := by
  simp only [total,w15]
  grind
theorem length16 (r : Int) : total (w16 r) 9=237600+280*(7*r-830) := by
  simp only [total,w16]
  grind
theorem fits (hr : 119≤r) :
    63*N*r+7*r*budget r ≤ N*(r-6)*(r+43) := by
  unfold budget count
  rw [length16]
  split
  · rw [length15]
    have := Seams.sq (r-210)
    unfold N
    grind
  rw [total]
  have := Seams.sq (r-119)
  unfold N
  grind

-- Twice the normalized room available before clipping, less the offset.
def slack (r A B : Int) := max 0 (room2 r A B-30)

theorem deep (a : Step r L x y z R p q v) (hr : 119≤r) (m : p+q+v≤27) :
    2*(r+43)≤slack r x L := by
  have hL := a.hL
  have hx := a.hx
  have hl := a.left
  have hv := a.hw
  have hp := a.hp
  have hg := (minimum_cap a).1 m
  unfold slack room2
  by_cases low : p+q+v<27
  · have := peak a low
    omega
  have t : p+q+v=27 := by omega
  by_cases j : q=14
  · subst q
    have h := a.triple
    have b := a.first
    have c := a.last
    obtain ⟨_,_,hK,k⟩ := sum_pair a
    rw [show p+v=13 by omega] at k
    have := nn (show 0≤12-p by omega) hK
    have := nn (show 0≤12-v by omega) hK
    have := congrArg (fun i => p*i) h
    have := congrArg (fun i => v*i) h
    have x0 : x≤12*(r-5) ∧ z≤12*(r-5) := by grind
    omega
  by_cases j1 : q=15
  · have := zero15 a t j1
    omega
  have := zero16 a t (by omega)
  omega

theorem slopes (a : Step r L x y z R p q v) (hr : 119≤r) (m : 28≤p+q+v) :
    (r-6)*(slack r R z-slack r x L)≤28*cost r p q v := by
  have hp := a.hp
  have hv := a.hw
  have hl := a.left
  have hd := a.right
  have hg := (minimum_cap a).2
  have k := (sum_pair a).1
  have g : slack r R z-slack r x L≤28*(p+q+v-27) ∧
      (16≤q → slack r R z-slack r x L≤25*(p+q+v-27)) := by
    unfold slack room2; omega
  have h := nn (show 0≤r-6 by omega) (show 0≤28*(p+q+v-27)-(slack r R z-slack r x L) by omega)
  unfold cost
  by_cases small : q≤15
  · grind
  have := nn (show 0≤r-6 by omega) (show 0≤25*(p+q+v-27)-(slack r R z-slack r x L) by omega)
  have := nn (show 0≤r-119 by omega) (show 0≤p+q+v-28 by omega)
  grind

-- Price in units of 1/(84*r*N). The interior component pays the
-- full integer deficit whenever a negative step crosses its own interval.
def raw (r d : Int) := 28*N*d + 42*r*(2*flux r d-budget r)
def wall (r A B : Int) := 3*N*(r-6)*slack r A B
def price (r A B : Int) := max (-(wall r A B)) (min (wall r A B) (raw r (A-B)))

theorem earned (a : Step r L x y z R p q v) (hr : 119≤r) (y0 : 27≤p+q+v ∨ 10*y≤189*r-90) :
    raw r (R-z)-raw r (x-L)≤84*N*cost r p q v := by
  have hl := a.left
  have hd := a.right
  have k := (sum_pair a).1
  unfold raw cost N
  by_cases low : p+q+v<27
  · obtain ⟨j,t⟩ := catchStep a (by omega) low
    unfold N at t
    have := nn (show 0≤r by omega) (show 0≤flux r (x-L)-flux r (R-z)-501600 by omega)
    have := congrArg (fun i => i*r) j
    grind
  have le : flux r (R-z)-flux r (x-L) ≤ 98400*(p+q+v-27) := by
    by_cases u : R-z≤x-L
    · have := flux_lip hr u
      omega
    have := flux_lip hr (show x-L≤R-z by omega)
    have : 0≤R-z-(x-L) ∧ R-z-(x-L)≤2*(p+q+v-27) := by
      by_cases j : q≤8
      · have := lowCap a j; omega
      omega
    omega
  have := nn (show 0≤r by omega) (show 0≤98400*(p+q+v-27)-(flux r (R-z)-flux r (x-L)) by omega)
  have := nn (show 0≤r-1 by omega) (show 0≤p+q+v-27 by omega)
  grind

theorem inside (hr : 119≤r) {A B : Int} (mark : lit r A B) (hA : 1≤A) (hB : 1≤B)
    (h : 2*(r+43)≤slack r A B) :
    price r A B=raw r (A-B) := by
  have := flux_size hr (A-B)
  have := fits hr
  have := nn (show 0≤r-6 by omega) (show 0≤slack r A B-2*(r+43) by omega)
  have := nn (show 0≤r by omega) (show 0≤flux r (A-B) by omega)
  have := nn (show 0≤r by omega) (show 0≤budget r-flux r (A-B) by omega)
  unfold lit at mark
  have u : -(wall r A B)≤raw r (A-B) ∧ raw r (A-B)≤wall r A B := by
    unfold wall raw
    unfold N at *
    grind
  unfold price; omega

theorem size (hr : 119≤r) (A B : Int) :
    -(7*N*r*slack r A B)≤price r A B ∧ price r A B≤7*N*r*slack r A B := by
  have h : 0≤slack r A B := by unfold slack; omega
  have := nn (show 0≤r-6 by omega) h
  have k : 0≤wall r A B ∧ wall r A B≤7*N*r*slack r A B := by
    unfold wall N; grind
  unfold price; omega

/-- No restriction on the number, position or order of negative steps. -/
theorem transfer (a : Step r L x y z R p q v) (hr : 119≤r) (y0 : 27≤p+q+v ∨ 10*y≤189*r-90) :
    price r R z-price r x L≤84*N*cost r p q v := by
  have e := earned a hr y0
  by_cases low : p+q+v≤27
  · have h := deep a hr low
    have h' := deep (flip a) hr (by omega)
    have eq : slack r z R=slack r R z := by unfold slack room2; omega
    rw [eq] at h'
    rw [inside hr a.start a.hx a.hL h,inside hr a.finish a.hR a.hz h']
    exact e
  have b := slopes a hr (by omega)
  have c := slopes (flip a) hr (by omega)
  have j : slack r z R=slack r R z ∧ slack r L x=slack r x L := by
    unfold slack room2; omega
  rw [j.1,j.2,show cost r v q p=cost r p q v by unfold cost; grind] at c
  have t : wall r R z-wall r x L≤84*N*cost r p q v ∧
      wall r x L-wall r R z≤84*N*cost r p q v := by
    unfold wall N
    grind
  unfold price; omega

inductive Path (r : Int) : Int → Int → Int → Int → Int → Prop where
  | nil (A B : Int) : Path r A B A B 0
  | cons {L x y z R p q v C F k : Int} (a : Step r L x y z R p q v)
      (y0 : 27≤p+q+v ∨ 10*y≤189*r-90) (b : Path r R z C F k) : Path r x L C F (cost r p q v+k)

theorem chain (hr : 119≤r) {A B C F k : Int} (a : Path r A B C F k) :
    price r C F-price r A B≤84*N*k := by
  induction a with
  | nil => omega
  | cons s y0 t ih =>
    have := transfer s hr y0
    unfold N at *; omega

theorem compensated (hr : 119≤r) {A B C F k : Int} (a : Path r A B C F k) :
    0≤r*slack r A B+12*k+r*slack r C F := by
  have t := chain hr a
  have u := size hr A B
  have j := size hr C F
  unfold N at *
  grind
end E612.Bands

