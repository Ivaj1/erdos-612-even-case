import Std
/-!
Erdős 612(ii), multiplier nine. All prices are scaled by 96 r.
The selected cuts and pair constraints are those in Odd.StripLocal.
There are no precomputed rank or window tables.
-/
namespace E612.Seams
set_option maxHeartbeats 2200000
set_option linter.unusedVariables false
abbrev nn {a b : Int} := @Int.mul_nonneg a b

def lit (r a b : Int) : Prop :=
  a+b+9<14*r ∧ 2*a+b<27*r-9 ∧ a+2*b<27*r-9
structure Step (r L x y z R p q w : Int) : Prop where
  hr : 16≤r
  hL : 1≤L
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hR : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=27*r-9+q
  left : L+q=z+p
  right : R+q=x+w
  first : q*x+p*y≤2*r*p*q
  last : q*z+w*y≤2*r*q*w
  start : lit r x L
  finish : lit r R z

variable {r L x y z R p q w : Int}
theorem flip (a : Step r L x y z R p q w) : Step r R z y x L w q p := by
  rcases a with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,aa,bb⟩
  unfold lit at aa bb
  constructor <;> try unfold lit
  all_goals grind

theorem sum_pair (a : Step r L x y z R p q w) :
    7≤q ∧ x+z≤14*r+q-11 ∧ 0≤x+z+(2*q-27)*r+9-q ∧
    q*(x+z)≤(p+w)*(x+z+(2*q-27)*r+9-q) := by
  rcases a with ⟨hr,_,hx,_,_,_,hp,hq,hw,ht,_,_,uu,vv,aa,_⟩
  unfold lit at aa
  have k := Int.mul_pos (show 0<q by omega) (show 0<x by omega)
  have v : y≤2*r*q := by
    by_cases u : 2*r*q<y
    · have := Int.mul_pos (show 0<p by omega) (show 0<y-2*r*q by omega)
      grind
    omega
  have qm : 7≤q := by
    by_cases u : q≤6
    · have := Int.mul_le_mul_of_nonneg_left u (show 0≤2*r by omega)
      omega
    omega
  have := congrArg (fun i => (p+w)*i) ht
  grind

theorem minimum_cap (a : Step r L x y z R p q w) :
     (p+q+w≤27 → 14≤q) ∧ (p+q+w≤28 → 12≤q) := by
  obtain ⟨k,ht,hK,hp⟩ := sum_pair a
  have hr := a.hr
  constructor
  · intro m
    by_cases u : q≤13
    · have := nn (show 0≤27-q-p-w by omega) hK
      have v : 0≤(27-2*q)*(x+z-(27-q)*r)+(27-q)*(9-q) := by grind
      by_cases c : q=13
      · subst q
        omega
      have := nn (show 0≤12-q by omega) (show 0≤r by omega)
      have := nn (show 0≤27-2*q by omega) (show 0≤15*r-(x+z) by omega)
      have := nn (show 0≤27-2*q by omega) (show 0≤(12-q)*r by grind)
      have := nn (show 0≤24-2*q by omega) (show 0≤15*r-(x+z) by omega)
      have := nn (show 0≤q-7 by omega) (show 0≤29-q by omega)
      grind
    omega
  · intro m
    by_cases u : q≤11
    · have := nn (show 0≤28-q-p-w by omega) hK
      have := nn (show 0≤28-2*q by omega) (show 0≤14*r-x-z by omega)
      have b := nn (show 0≤11-q by omega) (show 0≤33-2*q by omega)
      have := nn b (show 0≤r-16 by omega)
      have := nn (show 0≤11-q by omega) (show 0≤11-q by omega)
      grind
    omega

-- Below integer mass 27 the obstruction is forced into a small triangle.
theorem peak (a : Step r L x y z R p q w) (m : p+q+w<27) :
    14≤q ∧ 3*(x+z)≤25*r-35 ∧ 56*r+56≤3*y := by
  have lo := (minimum_cap a).1 (by omega)
  obtain ⟨_,_,hK,hs⟩ := sum_pair a
  have r0 := a.hr
  have t := a.triple
  have := nn (show 0≤26-q-p-w by omega) hK
  have key : (2*q-26)*(x+z)≤(26-q)*((2*q-27)*r+9-q) := by grind
  have c : 0≤(q-16)*((6*q-91)*r-(3*q+13)) := by
    by_cases k : q≤15
    · have := nn (show 0≤91-6*q by omega) (show 0≤r by omega)
      have := nn (show 0≤16-q by omega) (show 0≤(91-6*q)*r+(3*q+13) by grind)
      grind
    have := nn (show 0≤q-16 by omega) (show 0≤r-16 by omega)
    exact nn (by omega) (by grind)
  have b : 3*(x+z)≤25*r-35 := by
    by_cases d : 25*r-35<3*(x+z)
    · have := Int.mul_pos (show 0<2*q-26 by omega) (show 0<3*(x+z)-(25*r-35) by omega)
      grind
    omega
  refine ⟨lo,b,?_⟩
  by_cases k : 16≤q
  · omega
  have zq : q=14 ∨ q=15 := by omega
  rcases zq with zq|zq <;> subst q <;> omega

def margin (r a b : Int) := 27*r-38-2*(a+b)
def cap (r a b : Int) := 3*r*max 0 (margin r a b)
def fee (r a b : Int) := max (-(cap r a b)) (min (cap r a b) (32*(a-b)))
def room2 (r a b : Int) := min (2*(14*r-9-a-b)) (min (27*r-9-2*a-b) (27*r-9-a-2*b))

theorem capacity (r a b : Int) (hr : 16≤r) (ha : 1≤a) (hb : 1≤b) :
    -(3*r*max 0 (room2 r a b-30)) ≤ fee r a b ∧
    fee r a b ≤ 3*r*max 0 (room2 r a b-30) := by
  have t : max 0 (margin r a b) ≤ max 0 (room2 r a b-30) := by
    unfold margin room2
    omega
  have := Int.mul_le_mul_of_nonneg_left t (show 0≤3*r by omega)
  have := nn (show 0≤3*r by omega) (show 0≤max 0 (margin r a b) by omega)
  unfold fee cap
  omega

theorem zero15 (a : Step r L x y z R p q w) (m : p+q+w=27) (j : q=15) :
    x+L≤12*r-28 ∧ x-L≤10*r-16 := by
  obtain ⟨_,_,hK,hS⟩ := sum_pair a
  have hp := a.hp
  have hw := a.hw
  have hr := a.hr
  have hL := a.hL
  have ht := a.triple
  have hl := a.left
  have hu := a.first
  subst q
  have t : x+z≤12*r-24 := by
    rw [show p+w=12 by omega] at hS
    omega
  have k := congrArg (fun i => p*i) ht
  constructor
  · omega
  by_cases b : p≤10
  · have := nn (show 0≤10-p by omega) hK
    grind
  have v : p=11 := by omega
  subst p
  omega

theorem zero16 (a : Step r L x y z R p q w) (m : p+q+w=27) (j : 16≤q) :
    x+L≤11*r-12 := by
  obtain ⟨_,_,hK,hS⟩ := sum_pair a
  have hp := a.hp
  have hw := a.hw
  have hr := a.hr
  have hl := a.left
  have t : 2*(x+z)≤(p+w)*(2*r-1) := by
    by_cases bad : (p+w)*(2*r-1)<2*(x+z)
    · have := Int.mul_pos (show 0<2*q-27 by omega) (show 0<2*(x+z)-(p+w)*(2*r-1) by omega)
      have := congrArg (fun i => i*(x+z)) m
      grind
    omega
  have := nn (show 0≤11-p-w by omega) (show 0≤2*r-1 by omega)
  grind

theorem zero_fit (a : Step r L x y z R p q w) (hr : 28≤r) (m : p+q+w=27) :
    32*(x-L)≤cap r x L := by
  have lo := (minimum_cap a).1 (by omega)
  have hL := a.hL
  have h := nn (show 0≤3*r by omega) (show 0≤max 0 (margin r x L)-margin r x L by omega)
  unfold cap margin at *
  suffices u : 32*(x-L)≤3*r*(27*r-38-2*(x+L)) by grind
  by_cases b : q=14
  · obtain ⟨_,_,_,k⟩ := sum_pair a
    have hw := a.hw
    have hl := a.left
    subst q
    rw [show p+w=13 by omega] at k
    have := nn (show 0≤r by omega) (show 0≤13*r-67-(x+L) by omega)
    have := nn (show 0≤r-22 by omega) (show 0≤r-22 by omega)
    grind
  by_cases j : q=15
  · obtain ⟨k,d⟩ := zero15 a m j
    have := nn (show 0≤r by omega) (show 0≤12*r-28-(x+L) by omega)
    have := nn (show 0≤r-28 by omega) (show 0≤r-28 by omega)
    grind
  have t := zero16 a m (by omega)
  have := nn (show 0≤r by omega) (show 0≤11*r-12-(x+L) by omega)
  have := nn (show 0≤r-28 by omega) (show 0≤r-28 by omega)
  grind

theorem slope (r m q : Int) (hr : 24≤r) (hm : 1≤m)
    (hq : 7≤q) (hc : m≤1 → 12≤q) :
    r*(m+25-q)≤16*(r*m+9-q) := by
  by_cases k : 12≤q
  · have := nn (show 0≤r-24 by omega) (show 0≤m-1 by omega)
    have := nn (show 0≤r-24 by omega) (show 0≤q-12 by omega)
    grind
  have := nn (show 0≤r-24 by omega) (show 0≤m-2 by omega)
  have := nn (show 0≤r-24 by omega) (show 0≤q-7 by omega)
  grind

theorem paid (a : Step r L x y z R p q w) (hr : 24≤r) (m : 28≤p+q+w) :
    fee r R z-fee r x L≤96*(r*(p+q+w-27)+9-q) := by
  have hp := a.hp
  have hw := a.hw
  have hl := a.left
  have hd := a.right
  have qq := (sum_pair a).1
  have sm := (minimum_cap a).2
  have h := slope r (p+q+w-27) q hr (by omega) qq (by omega)
  have h1 : max 0 (margin r R z)-max 0 (margin r x L)≤2*(p+w-2) := by
    unfold margin; omega
  have h2 : max 0 (margin r x L)-max 0 (margin r R z)≤2*(p+w-2) := by
    unfold margin; omega
  have p1 := Int.mul_le_mul_of_nonneg_left h1 (show 0≤3*r by omega)
  have p2 := Int.mul_le_mul_of_nonneg_left h2 (show 0≤3*r by omega)
  have p3 := nn (show 0≤3*r-1 by omega) (show 0≤p+q+w-27 by omega)
  have u : cap r R z-cap r x L≤96*(r*(p+q+w-27)+9-q) := by unfold cap; grind
  have v : cap r x L-cap r R z≤96*(r*(p+q+w-27)+9-q) := by unfold cap; grind
  have b : 32*(R-z)-32*(x-L)≤96*(r*(p+q+w-27)+9-q) := by grind
  unfold fee
  omega

theorem transfer (a : Step r L x y z R p q w) (hr : 28≤r) (m : 27≤p+q+w) :
    fee r R z-fee r x L≤96*(r*(p+q+w-27)+9-q) := by
  by_cases e : p+q+w=27
  · have b := zero_fit a hr e
    have c := zero_fit (flip a) hr (by omega)
    have k : cap r z R=cap r R z := by unfold cap margin; rw [Int.add_comm z R]
    rw [k] at c
    have hl := a.left
    have hd := a.right
    rw [e,show (27:Int)-27=0 by decide,Int.mul_zero]
    unfold fee
    omega
  exact paid a (by omega) (by omega)

-- A chain may consist of no steps. Endpoints (A,B) and (C,D)
-- use the orientation (x,L) and (R,z). k is r times cost.
inductive Chain (r : Int) : Int → Int → Int → Int → Int → Prop where
  | nil (a b : Int) : Chain r a b a b 0
  | cons {L x y z R p q w C D k : Int} (s : Step r L x y z R p q w)
      (low : 3*y<56*r+56) (tail : Chain r R z C D k) :
      Chain r x L C D (r*(p+q+w-27)+9-q+k)

theorem chain {A B C D k : Int} (hr : 28≤r) (a : Chain r A B C D k) :
    fee r C D-fee r A B≤96*k := by
  induction a with
  | nil => omega
  | @cons L x y z R p q w C D k s low tail ih =>
    have m : 27≤p+q+w := by
      by_cases bad : p+q+w<27
      · have := peak s bad
        omega
      omega
    have := transfer s hr m
    omega

theorem compensate {A B C D k : Int} (hr : 28≤r) (a : Chain r A B C D k)
    (hA : 1≤A) (hB : 1≤B) (hC : 1≤C) (hD : 1≤D) :
    0≤96*k+3*r*max 0 (room2 r A B-30)+3*r*max 0 (room2 r C D-30) := by
  have := chain hr a
  have := capacity r A B (by omega) hA hB
  have := capacity r C D (by omega) hC hD
  omega


-- A second transport estimate. Works at every rank from 16,
-- with true deficits in the central part.
def cost (r p q w : Int) := r*(p+q+w-27)+9-q
def S (a b : Int) := a+b
def D (a b : Int) := a-b

theorem shoulder_cap (a : Step r L x y z R p q w) (m : p+q+w=29) :
    11≤q := by
  obtain ⟨k,ht,hK,hp⟩ := sum_pair a
  have hr := a.hr
  by_cases u : q≤10
  · have := nn (show 0≤29-2*q by omega) (show 0≤14*r-x-z by omega)
    have := congrArg (fun i => i*(x+z+(2*q-27)*r+9-q)) m
    have b := nn (show 0≤10-q by omega) (show 0≤37-2*q by omega)
    have := nn b (show 0≤r-16 by omega)
    have := nn (show 0≤10-q by omega) (show 0≤10-q by omega)
    grind
  omega

theorem shoulder (a : Step r L x y z R p q w) (m : 29≤p+q+w) :
    7*r*(S x L-S R z)≤60*cost r p q w := by
  obtain ⟨k,_,_,_⟩ := sum_pair a
  have hr := a.hr
  have hw := a.hw
  have hl := a.left
  have hd := a.right
  have j : 7*(S x L-S R z)≤7*(p+q+w-27+25-q) := by unfold S; omega
  have := Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega)
  unfold cost
  by_cases t : p+q+w=29
  · have u := shoulder_cap a t
    have := nn (show 0≤q-11 by omega) (show 0≤r-16 by omega)
    have := congrArg (fun i => r*i) t
    grind
  have := nn (show 0≤q-7 by omega) (show 0≤r-16 by omega)
  have := nn (show 0≤p+q+w-30 by omega) (show 0≤r-16 by omega)
  grind

theorem core (a : Step r L x y z R p q w) (m : 26≤p+q+w) :
    5*r*(D R z-D x L)≤60*cost r p q w := by
  obtain ⟨k,_,_,_⟩ := sum_pair a
  obtain ⟨l,b⟩ := minimum_cap a
  have hr := a.hr
  have hl := a.left
  have hd := a.right
  have id : D R z-D x L=p+q+w-27-3*(q-9) := by unfold D; omega
  rw [id]
  unfold cost
  by_cases t : p+q+w≤27
  · have := nn (show 0≤q-14 by omega) (show 0≤r-4 by omega)
    have := nn (show 0≤p+q+w-26 by omega) (show 0≤r by omega)
    grind
  have := nn (show 0≤q-7 by omega) (show 0≤r-4 by omega)
  have := nn (show 0≤p+q+w-28 by omega) (show 0≤r by omega)
  grind

-- A negative step has small incoming first coordinate, even if
-- the other endpoint is allowed its largest possible width.
theorem coordinate (a : Step r L x y z R p q w) (m : p+q+w<27) :
    2*x≤15*r-21 := by
  obtain ⟨j,_,_⟩ := peak a m
  obtain ⟨k,_,hk,hs⟩ := sum_pair a
  have hp := a.hp
  have hw := a.hw
  have hr := a.hr
  have ht := a.triple
  have hx := a.first
  have := nn (show 0≤26-q-p-w by omega) hk
  have := nn (show 0≤25-q-p by omega) hk
  have := congrArg (fun i => p*i) ht
  have ca : q*x≤(25-q)*(x+z+(2*q-27)*r+9-q) := by grind
  have cb : (2*q-26)*(x+z+(2*q-27)*r+9-q)≤q*((2*q-27)*r+9-q) := by grind
  have cr : (2*q-26)*x≤(25-q)*((2*q-27)*r+9-q) := by
    have := Int.mul_le_mul_of_nonneg_left ca (show 0≤2*q-26 by omega)
    have := Int.mul_le_mul_of_nonneg_left cb (show 0≤25-q by omega)
    by_cases t : (25-q)*((2*q-27)*r+9-q)<(2*q-26)*x
    · have := Int.mul_pos (show 0<q by omega) (show 0<(2*q-26)*x-(25-q)*((2*q-27)*r+9-q) by omega)
      grind
    omega
  have v : 0≤(q-16)*(2*(q-15)*r-(q+3)) := by
    by_cases u : q≤15
    · have := nn (show 0≤15-q by omega) (show 0≤r by omega)
      have := nn (show 0≤16-q by omega) (show 0≤2*(15-q)*r+(q+3) by grind)
      grind
    have := nn (show 0≤q-16 by omega) (show 0≤r-16 by omega)
    exact nn (by omega) (by grind)
  by_cases d : 15*r-21<2*x
  · have := Int.mul_pos (show 0<2*q-26 by omega) (show 0<2*x-(15*r-21) by omega)
    grind
  omega

theorem turn (a : Step r L x y z R p q w) (m : p+q+w<27) :
    2*(7*S x L+5*D x L)≤7*(27*r-38) := by
  obtain ⟨lo,u,_⟩ := peak a m
  have h := coordinate a m
  have l := a.left
  have hw := a.hw
  have hr := a.hr
  unfold S D
  omega

-- Concatenation. A path is traversed in the forward direction, except
-- for the right outer segment which is entered reflected.
inductive Walk (r n : Int) : Int → Int → Int → Int → Int → Prop where
  | nil (a b : Int) : Walk r n a b a b 0
  | cons {L x y z R p q w A B k : Int} (s : Step r L x y z R p q w)
      (m : n≤p+q+w) (tail : Walk r n R z A B k) :
      Walk r n x L A B (cost r p q w+k)

theorem outside {A B C F k : Int} (a : Walk r 29 A B C F k) :
    7*r*(S A B-S C F)≤60*k := by
  induction a with
  | nil => grind
  | cons s m tail ih =>
    have := shoulder s m
    grind

theorem inside {A B C F k : Int} (a : Walk r 26 A B C F k) :
    5*r*(D C F-D A B)≤60*k := by
  induction a with
  | nil => grind
  | cons s m tail ih =>
    have := core s m
    grind

-- Credit / 120r = [reach-15]_+/6.
def credit (r A B : Int) := 10*r*max 0 (room2 r A B-30)

theorem startCredit {A B : Int} (hr : 16≤r) (hA : 1≤A) (hB : 1≤B) :
    7*r*(27*r-38-2*S A B) ≤ credit r A B := by
  have u : 7*(27*r-38-2*S A B)≤10*max 0 (room2 r A B-30) := by
    unfold S room2
    omega
  have := Int.mul_le_mul_of_nonneg_left u (show 0≤r by omega)
  unfold credit
  grind

theorem oneSide {A B C F k : Int} (hr : 16≤r) (hA : 1≤A) (hB : 1≤B)
    (a : Walk r 29 A B C F k) (u : 2*(7*S C F+5*D C F)≤7*(27*r-38)) :
    10*r*D C F≤120*k+credit r A B := by
  have := startCredit hr hA hB
  have := outside a
  have := Int.mul_le_mul_of_nonneg_left u (show 0≤r by omega)
  grind

theorem compensate26 {A B C F I J M N k l n : Int} (hr : 16≤r)
    (hA : 1≤A) (hB : 1≤B) (hM : 1≤M) (hN : 1≤N)
    (a : Walk r 29 A B C F k) (b : Walk r 26 C F I J l) (c : Walk r 29 N M J I n)
    (u : 2*(7*S C F+5*D C F)≤7*(27*r-38))
    (v : 2*(7*S J I+5*D J I)≤7*(27*r-38)) :
    0≤120*(k+l+n)+credit r A B+credit r M N := by
  have e := oneSide hr hA hB a u
  have f := oneSide hr hN hM c v
  have g := inside b
  have eq : credit r N M=credit r M N := by
    have j : room2 r N M=room2 r M N := by unfold room2; omega
    unfold credit; rw [j]
  unfold D at *
  grind

-- Stronger algebraic bounds for sums below 26. e = 27-(p+q+w).
theorem deficit_bound (a : Step r L x y z R p q w) (e : Int)
    (j : 1≤e) (m : p+q+w=27-e) :
    (2*q-27+e)*x≤(26-e-q)*((2*q-27)*r+9-q) := by
  obtain ⟨k,_,hk,hs⟩ := sum_pair a
  obtain ⟨lo,_,_⟩ := peak a (by omega)
  have hw := a.hw
  have hu := a.first
  have := nn (show 0≤26-e-q-p by omega) hk
  have := congrArg (fun i => p*i) a.triple
  have := congrArg (fun i => i*(x+z+(2*q-27)*r+9-q)) m
  have ca : q*x≤(26-e-q)*(x+z+(2*q-27)*r+9-q) := by grind
  have cb : (2*q-27+e)*(x+z+(2*q-27)*r+9-q)≤q*((2*q-27)*r+9-q) := by grind
  have := Int.mul_le_mul_of_nonneg_left ca (show 0≤2*q-27+e by omega)
  have := Int.mul_le_mul_of_nonneg_left cb (show 0≤26-e-q by have := a.hp; omega)
  by_cases t : (26-e-q)*((2*q-27)*r+9-q)<(2*q-27+e)*x
  · have := Int.mul_pos (show 0<q by omega) (show 0<(2*q-27+e)*x-(26-e-q)*((2*q-27)*r+9-q) by omega)
    grind
  omega

theorem coordinate25 (a : Step r L x y z R p q w) (m : p+q+w=25) :
    7*x≤40*r-56 := by
  have u := deficit_bound a 2 (by decide) (by omega)
  have hr := a.hr
  obtain ⟨lo,_,_⟩ := peak a (by omega)
  have v : 0≤(q-16)*((14*q-221)*r-7*(q-1)) := by
    by_cases b : q≤15
    · have := nn (show 0≤221-14*q by omega) (show 0≤r by omega)
      have := nn (show 0≤16-q by omega) (show 0≤(221-14*q)*r+7*(q-1) by grind)
      grind
    by_cases t : q=16
    · subst q; grind
    have := nn (show 0≤q-17 by omega) (show 0≤r-16 by omega)
    exact nn (by omega) (by grind)
  by_cases d : 40*r-56<7*x
  · have := Int.mul_pos (show 0<2*q-25 by omega) (show 0<7*x-(40*r-56) by omega)
    grind
  omega

theorem sq (x : Int) : 0≤x*x := by
  by_cases u : 0≤x
  · exact nn u u
  have := nn (show 0≤ -x by omega) (show 0≤ -x by omega)
  grind

theorem envelope (e h : Int) (he : 1≤e) (hh : 1≤h) :
    e*h*(25-2*e-h)≤27*(e+h) := by
  have a := nn (show 0≤e by omega) (show 0≤h by omega)
  have := sq (10*e-7*h)
  have := sq (4*e-3*h)
  have := sq h
  have u : 625*e*h≤108*(e+h)*(2*e+h) := by grind
  have := nn a (sq (2*(2*e+h)-25))
  by_cases b : 27*(e+h)<e*h*(25-2*e-h)
  · have := Int.mul_pos (show 0<2*e+h by omega) (show 0<e*h*(25-2*e-h)-27*(e+h) by omega)
    grind
  omega

theorem product_bound (a : Step r L x y z R p q w) (e : Int)
    (j : 1≤e) (m : p+q+w=27-e) : 2*e*x≤27*r := by
  have v := deficit_bound a e j m
  have hp := a.hp
  have hw := a.hw
  have hr := a.hr
  obtain ⟨lo,_,_⟩ := peak a (by omega)
  have := nn (show 0≤26-e-q by omega) (show 0≤q-9 by omega)
  have k : (2*q-27+e)*x≤(26-e-q)*(2*q-27)*r := by grind
  have := Int.mul_le_mul_of_nonneg_left k (show 0≤2*e by omega)
  have := Int.mul_le_mul_of_nonneg_left (envelope e (2*q-27) j (by omega)) (show 0≤r by omega)
  by_cases b : 27*r<2*e*x
  · have := Int.mul_pos (show 0<2*q-27+e by omega) (show 0<2*e*x-27*r by omega)
    grind
  omega

theorem lowCap (a : Step r L x y z R p q w) (j : q≤8) : 33≤p+q+w := by
  obtain ⟨k,ht,hK,hp⟩ := sum_pair a
  have hr := a.hr
  have hx := a.hx
  have hz := a.hz
  by_cases t : p+q+w≤32
  · have := nn (show 0≤25-p-w by omega) hK
    have := nn (show 0≤q-7 by omega) (show 0≤x+z by omega)
    have := nn (show 0≤8-q by omega) (show 0≤r by omega)
    grind
  omega

def rate (e : Int) : Int :=
  if e=1 then 100 else if e=2 then 168 else min (75*e) 525

theorem rating (e : Int) (hj : 1≤e) (hm : e≤11) :
    100≤rate e ∧ rate e≤525 ∧ 1200*e+375≤rate e*(15+e) := by
  by_cases k : e=1
  · subst e; decide
  by_cases l : e=2
  · subst e; decide
  unfold rate
  rw [ite_eq_right k,ite_eq_right l]
  by_cases u : e≤7
  · rw [show min (75*e) 525=75*e by omega]
    have := sq (e-3)
    grind
  rw [show min (75*e) 525=525 by omega]
  omega

theorem pay_middle (r m q e k : Int) (hr : 16≤r) (hq : 7≤q)
    (hm : -e≤m) (lo : m<0 → 14≤q) (lg : q≤8 → 6≤m)
    (ko : 100≤k) (ki : k≤525) (ke : 1200*e+375≤k*(15+e)) :
    k*r*(m-3*(q-9))≤1200*(r*m+9-q) := by
  have a := nn (show 0≤k-100 by omega) (show 0≤r-16 by omega)
  have b : 0≤3*k*r-1200 := by grind
  have c := nn (show 0≤1200-k by omega) (show 0≤r by omega)
  by_cases t : m<0
  · have := nn c (show 0≤m+e by omega)
    have := nn b (show 0≤q-14 by omega)
    have := Int.mul_le_mul_of_nonneg_left ke (show 0≤r by omega)
    grind
  by_cases u : 9≤q
  · have := nn c (show 0≤m by omega)
    have := nn b (show 0≤q-9 by omega)
    grind
  have := nn c (show 0≤m-6 by omega)
  have := nn b (show 0≤q-7 by omega)
  have := nn (show 0≤525-k by omega) (show 0≤r by omega)
  grind

theorem pay_step (a : Step r L x y z R p q w) (e : Int)
    (j : 1≤e) (h : e≤11) (m : 27-e≤p+q+w) :
    rate e*r*(D R z-D x L)≤1200*cost r p q w := by
  have hl := a.left
  have hd := a.right
  have id : D R z-D x L=p+q+w-27-3*(q-9) := by unfold D; omega
  obtain ⟨k1,k2,k3⟩ := rating e j h
  obtain ⟨k,_,_,_⟩ := sum_pair a
  have ht := (minimum_cap a).1
  have hj := lowCap a
  unfold cost
  rw [id]
  exact pay_middle r (p+q+w-27) q e (rate e) a.hr k (by omega) (by omega) (by omega) k1 k2 k3

theorem turn_all (a : Step r L x y z R p q w) (e : Int)
    (j : 1≤e) (m : p+q+w=27-e) :
    2*(140*S x L+rate e*D x L)≤140*(27*r-38) := by
  have hr := a.hr
  have hL := a.hL
  have hx := a.hx
  by_cases e1 : e=1
  · subst e
    have := turn a (by omega)
    rw [show rate 1=100 by decide]
    omega
  by_cases e2 : e=2
  · subst e
    have := coordinate25 a (by omega)
    rw [show rate 2=168 by decide]
    unfold S D
    omega
  have := product_bound a e j m
  have k : 140≤rate e ∧ rate e≤75*e := by unfold rate; rw [ite_eq_right e1,ite_eq_right e2]; omega
  have := nn (show 0≤rate e-140 by omega) (show 0≤L by omega)
  have := nn (show 0≤75*e-rate e by omega) (show 0≤x by omega)
  have := nn (show 0≤e-3 by omega) (show 0≤x by omega)
  unfold S D
  grind

def Door (r e A B : Int) := 2*(140*S A B+rate e*D A B)≤140*(27*r-38)

theorem middleWalk {A B C F k e : Int} (j : 1≤e) (h : e≤11)
    (a : Walk r (27-e) A B C F k) :
    rate e*r*(D C F-D A B)≤1200*k := by
  induction a with
  | nil => grind
  | cons s m tail ih =>
    have := pay_step s e j h m
    grind

theorem oneSideAll {A B C F k e : Int} (hr : 16≤r) (hA : 1≤A) (hB : 1≤B)
    (a : Walk r 29 A B C F k) (u : Door r e C F) :
    rate e*r*D C F≤1200*k+10*credit r A B := by
  have := startCredit hr hA hB
  have := outside a
  unfold Door at u
  have := Int.mul_le_mul_of_nonneg_left u (show 0≤r by omega)
  grind

/-- Uniform compensation. The two Door conditions follow from turn_all
    whenever the greatest deficit occurs at both ends of the middle walk. -/
theorem compensateAll {A B C F I J M N k l n e : Int} (hr : 16≤r)
    (j : 1≤e) (h : e≤11) (hA : 1≤A) (hB : 1≤B) (hM : 1≤M) (hN : 1≤N)
    (a : Walk r 29 A B C F k) (b : Walk r (27-e) C F I J l) (c : Walk r 29 N M J I n)
    (u : Door r e C F) (v : Door r e J I) :
    0≤120*(k+l+n)+credit r A B+credit r M N := by
  have ea := oneSideAll hr hA hB a u
  have eb := oneSideAll hr hN hM c v
  have ec := middleWalk j h b
  have eq : credit r N M=credit r M N := by
    have zq : room2 r N M=room2 r M N := by unfold room2; omega
    unfold credit; rw [zq]
  unfold D at *
  grind

theorem thin (a : Step r L x y z R p q w) (h : L=z) (u : z≤r) :
    29≤p+q+w := by
  have l := a.left
  have f := a.first
  have j := a.triple
  have hq := a.hq
  have hw := a.hw
  have hr := a.hr
  have v : p=q := by omega
  subst p
  by_cases b : q≤13
  · have := nn (show 0≤13-q by omega) (show 0≤2*r-1 by omega)
    have t : 2*r*q<x+y := by grind
    have := Int.mul_pos (show 0<q by omega) (show 0<x+y-2*r*q by omega)
    grind
  omega

end E612.Seams

