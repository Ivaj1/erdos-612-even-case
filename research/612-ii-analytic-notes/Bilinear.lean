import Std
/-!
Erdős 612(ii). A bilinear price for entire runs of triples.
All variables are integers. No imported graph results and no external data.
Checked using Lean 4.37.1.
-/
namespace Bilinear
set_option maxHeartbeats 3200000
private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
  grind

/-- Check the discriminant without enumerating any q or r. -/
private theorem discr (q a b c : Int) (ha : 0 < a) (hc : 0 ≤ 4*a*c-b*b) :
    0 ≤ a*q*q+b*q+c := by
  have hs := sq (2*a*q+b)
  apply Int.nonneg_of_mul_nonneg_left (b:=4*a) _ (by omega)
  grind

private theorem polys (t q : Int) (ht : 5 ≤ t) (ht' : t ≤ 10) :
    let U := 4*q-3*t+1
    let h := 2*q-3*t
    0 ≤ U*(t*(13*q-20*t)-4*q*h)+q*(8*h*h+3*t*(7*t+8*h)) ∧
    0 ≤ U*(t*(13*q-20*t)-4*q*h+7*t+8*h)+8*q*h*h ∧
    0 ≤ U*(t*(13*q-20*t)-4*q*h+7*t-8)+8*q*h*h := by
  have b1 : 0 ≤ 4*(76*t-8)*(60*t*t*t-20*t*t) - (25*t-134*t*t)*(25*t-134*t*t) := by
    have := Int.mul_nonneg (sq t) (show 0 ≤ 284*t*t-1300*t+15 by
      have := Int.mul_nonneg (show 0 ≤ t-5 by omega) (show 0 ≤ 284*t+120 by omega)
      grind)
    grind
  have b2 : 0 ≤ 4*(28*t+56)*(60*t*t*t+31*t*t-17*t) -
      (16-91*t-83*t*t)*(16-91*t-83*t*t) := by
    have := Int.mul_nonneg (sq t) (show 0 ≤ (1806-169*t)*t-1160 by
      have := Int.mul_nonneg (show 0 ≤ 10-t by omega) (show 0 ≤ 169*t-116 by omega)
      grind)
    have hx := Int.mul_nonneg (show 0 ≤ t-5 by omega) (show 0 ≤ t+5 by omega)
    have hz := Int.mul_nonneg (show 0 ≤ t-5 by omega) (show 0 ≤ 575*t+1979 by omega)
    grind
  have b3 : 0 ≤ 4*(28*t-8)*(60*t*t*t-41*t*t+31*t-8) -
      (-32+53*t-83*t*t)*(-32+53*t-83*t*t) := by
    have := Int.mul_nonneg (sq t) (show 0 ≤ (2286-169*t)*t-5960 by
      have := Int.mul_nonneg (show 0 ≤ 10-t by omega) (show 0 ≤ 169*t-596 by omega)
      grind)
    have hx := Int.mul_nonneg (show 0 ≤ t-5 by omega) (show 0 ≤ t+5 by omega)
    have hz := Int.mul_nonneg (show 0 ≤ t-5 by omega) (show 0 ≤ 575*t+1979 by omega)
    grind
  have c1 := discr q _ _ _ (by omega) b1
  have c2 := discr q _ _ _ (by omega) b2
  have c3 := discr q _ _ _ (by omega) b3
  dsimp only
  constructor
  · grind
  constructor
  · grind
  · grind


/-- Extend a linear inequality to the largest denominator using a
nonnegative numerator. U and K are scaled to avoid division by two. -/
private theorem extend (E K U C N : Int) (hk : 0 < K) (hu : 2*K ≤ U)
    (hn : 0 ≤ N) (he : K*C + N ≤ K*E) (h : 0 ≤ U*C + 2*N) :
    0 ≤ E := by
  have ha := Int.mul_le_mul_of_nonneg_right hu hn
  have hb := Int.mul_le_mul_of_nonneg_left he (show 0 ≤ U by omega)
  have hc := Int.mul_nonneg (show 0 ≤ K by omega) h
  apply Int.nonneg_of_mul_nonneg_left (b:=U*K) _
    (Int.mul_pos (by omega) hk)
  grind

private theorem low (r t q a : Int) (hr : 16 ≤ r) (ht : 5 ≤ t) (ht' : t ≤ 10)
    (hq : 4*q ≥ 3*t+1) (hq' : q ≤ t) (ha : a = r*(2*q-3*t)+t-q) :
    0 ≤ r*(4*q-3*t+1)*(r*t*(13*q-20*t)-4*q*a) +
      q*(8*a*a+3*r*t*(7*r*t+8*a)) := by
  have p := Int.mul_nonneg (sq r) (polys t q ht ht').1
  have e : 0 ≤ 2*(a+r*(2*q-3*t))+6*r*t-r*(4*q-3*t+1) := by
    have := Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ 4*q-3*t-1 by omega)
    grind
  have := Int.mul_nonneg (show 0 ≤ q by omega)
    (Int.mul_nonneg (show 0 ≤ a-r*(2*q-3*t) by omega) e)
  grind

private theorem middle (r t q a L : Int) (hr : 16 ≤ r) (ht : 5 ≤ t) (ht' : t ≤ 10)
    (lo : t < q) (hi : q ≤ 2*t) (ha : a = r*(2*q-3*t)+t-q)
    (hl : L=7*r*t+8*a ∨ L=7*r*t-8*r) :
    0 ≤ r*(4*q-3*t+1)*(r*t*(13*q-20*t)-4*q*a+L)+8*q*a*a := by
  let U := 4*q-3*t+1
  let A := r*(2*q-3*t)
  have hU : 0 ≤ r*U := Int.mul_nonneg (by omega) (by unfold U; omega)
  have e : 0 ≤ q*(r*U-2*(a+A))-2*r*U := by
    have e₁ : 0 ≤ q*(9*t-4*q+1)-2*U := by
      have := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ 9*t-4*q-5 by omega)
      unfold U
      grind
    have e₂ := Int.mul_nonneg (show 0 ≤ r by omega) e₁
    have e₃ := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ A-a by unfold A; omega)
    unfold U A at *
    grind
  have he := Int.mul_nonneg (show 0 ≤ A-a by unfold A; omega) e
  have he' := Int.mul_nonneg (show 0 ≤ A-a by unfold A; omega) hU
  have p := Int.mul_nonneg (sq r) (polys t q ht ht').2.1
  have p' := Int.mul_nonneg (sq r) (polys t q ht ht').2.2
  unfold A U at *
  rcases hl with h|h <;> subst L <;> grind

private theorem high (r t q a L : Int) (hr : 16 ≤ r) (ht : 5 ≤ t)
    (lo : 2*t ≤ q) (hi : q ≤ 3*t) (hl : 0 ≤ L) :
    0 ≤ r*(4*q-3*t+1)*(r*t*(13*q-20*t)-4*q*a+L)+8*q*a*a := by
  let U := 4*q-3*t+1
  have e : 0 ≤ 2*t*(13*q-20*t)-q*U := by
    have := Int.mul_nonneg (show 0 ≤ q-2*t by omega) (show 0 ≤ 21*t-4*q-1 by omega)
    have h := Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t-1 by omega)
    unfold U
    grind
  have e₂ := Int.mul_nonneg (show 0 ≤ U by unfold U; omega) (Int.mul_nonneg (sq r) e)
  have e₃ := Int.mul_nonneg (show 0 ≤ q by omega) (sq (4*a-r*U))
  have e₄ := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ U by unfold U; omega)) hl
  unfold U at *
  grind


private theorem residual (r t q z w K a : Int) (hr : 16 ≤ r) (ht : 5 ≤ t)
    (ht' : t ≤ 10) (hq : t < q) (hz : 0 ≤ z) (hz' : 2*z ≤ 3*r*t)
    (hw : 1 ≤ w) (hk : 0 < K) (hk' : K ≤ 2*r*q) (hwk : q*z ≤ w*K)
    (ha : a = r*(2*q-3*t)+t-q) :
    ∃ L, (L=7*r*t+8*a ∨ L=7*r*t-8*r) ∧ 0 ≤ L ∧
      K*L ≤ q*(7*r*t+8*a)*z+(7*r*t-4*z)*(w*K-q*z) := by
  let L := min (7*r*t+8*a) (7*r*t-8*r)
  have rt := Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ t-5 by omega)
  have hL : 0 ≤ L := by
    have := Int.mul_nonneg (show 0 ≤ r-16 by omega) (show 0 ≤ 16*q-17*t by omega)
    unfold L
    grind
  have b := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ q by omega) hz)
    (show 0 ≤ 7*r*t+8*a-L by unfold L; omega)
  refine ⟨L,by unfold L; omega,hL,?_⟩
  by_cases c : K ≤ q*z
  · have := Int.mul_nonneg (show 0 ≤ q*z-K by omega) hL
    have e := Int.mul_nonneg (show 0 ≤ 7*r*t-4*z by grind)
      (show 0 ≤ w*K-q*z by omega)
    grind
  · have zz : z ≤ 2*r := Int.le_of_mul_le_mul_right (by grind) (by omega : 0 < q)
    have h₁ := Int.mul_nonneg (show 0 ≤ 7*r*t-4*z-L by unfold L; omega)
      (show 0 ≤ w*K-q*z by omega)
    have h₂ := Int.mul_nonneg hL (Int.mul_nonneg (show 0 ≤ w-1 by omega)
      (show 0 ≤ K by omega))
    grind

def energy (r t x z p q w : Int) :=
  r*t*(13*q-20*t)+7*r*t*w-4*((q-p)*x-(q-w)*z)

/-- The only two pairing constraints used. One auxiliary variable is
K = 2 r q - y, and a = K - x - z. -/
private theorem multiply (r t x z p q w K a : Int)
    (hx : 0 ≤ x) (hpx : q*x ≤ K*p) (hk : K=x+z+a) :
    K*(r*t*(13*q-20*t)-4*q*a)+4*q*a*a+q*(7*r*t+8*a)*z+
      (7*r*t-4*z)*(w*K-q*z) ≤ K * energy r t x z p q w := by
  have := Int.mul_nonneg hx (show 0 ≤ K*p-q*x by omega)
  subst K
  unfold energy
  grind

/-- Hypotheses depend only on a single triple. -/
structure Window (r t x y z p q w : Int) : Prop where
  rank : 16 ≤ r
  mul : 5 ≤ t
  cap : t ≤ 10
  prev : 1 ≤ p
  last : 1 ≤ w
  pos : 1 ≤ q
  live : 1 ≤ x ∧ 1 ≤ z
  total : x+y+z=(3*r-1)*t+q
  left : x*q+y*p ≤ 2*r*p*q
  right : y*w+z*q ≤ 2*r*q*w
  big : (3*t-1)*r ≤ 2*y
  centre : 3*t+1 ≤ 4*q
  side : 2*x ≤ 3*r*t ∧ 2*z ≤ 3*r*t

theorem deposit {r t x y z p q w : Int} (h : Window r t x y z p q w) :
    0 ≤ energy r t x z p q w := by
  obtain ⟨hr,ht,ht',hp,hw,hq,⟨hx,hz⟩,htot,h₁,h₂,hy,hc,⟨hxs,hzs⟩⟩ := h
  let K := 2*r*q-y
  let a := r*(2*q-3*t)+t-q
  have rt := Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ t by omega)
  have px : q*x ≤ K*p := by unfold K; grind
  have wz : q*z ≤ w*K := by unfold K; grind
  have kpos : 0 < K := by
    have hqz := Int.mul_pos (show 0 < q by omega) (show 0 < z by omega)
    exact Int.pos_of_mul_pos_right (by omega : 0 < w*K) (by omega : 0 < w)
  have ku : 2*K ≤ r*(4*q-3*t+1) := by unfold K; grind
  have kk : K ≤ 2*r*q := by
    have := Int.mul_nonneg (show 0 ≤ 3*t-1 by omega) (show 0 ≤ r by omega)
    unfold K; grind
  have e := multiply r t x z p q w K a (by omega) px (by unfold K a; grind)
  by_cases lowQ : q ≤ t
  · have neg : 7*r*t+8*a ≤ 0 := by
      have := Int.mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ 17*t-16*q by omega)
      unfold a; grind
    have b := Int.mul_nonneg (show 0 ≤ 7*r*t-4*z by grind) (show 0 ≤ w*K-q*z by omega)
    have l := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ q by omega)
      (show 0 ≤ -(7*r*t+8*a) by omega)) (show 0 ≤ 3*r*t-2*z by omega)
    have n : 0 ≤ 8*a*a+3*r*t*(7*r*t+8*a) := by
      have := sq (2*a+3*r*t)
      have := sq (r*t)
      grind
    have n' := Int.mul_nonneg (show 0 ≤ q by omega) n
    have positive := extend (2*energy r t x z p q w) K _ (2*(r*t*(13*q-20*t)-4*q*a))
      (q*(8*a*a+3*r*t*(7*r*t+8*a))) kpos ku n' (by grind (ringSteps := 500000))
      (by have := low r t q a hr ht ht' hc lowQ rfl; grind (ringSteps := 500000))
    omega
  by_cases large : 3*t ≤ q
  · have l₁ := Int.mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ 7*r*t-4*z by grind)
    have l₂ := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ 3*r*t-2*x by omega)
    have l₃ := Int.mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ x by omega)
    have l₄ := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ z by omega)
    have l₅ := Int.mul_nonneg rt (show 0 ≤ 7*q-20*t by omega)
    unfold energy
    grind
  obtain ⟨L,kind,nonneg,bd⟩ := residual r t q z w K a hr ht ht' (by omega)
    (by omega) hzs hw kpos kk wz rfl
  have n := Int.mul_nonneg (show 0 ≤ 4*q by omega) (sq a)
  refine extend _ K _ (r*t*(13*q-20*t)-4*q*a+L) (4*q*a*a) kpos ku
    (by grind) (by grind) ?_
  by_cases lo : q ≤ 2*t
  · have := middle r t q a L hr ht ht' (by omega) lo rfl kind
    grind
  · have := high r t q a L hr ht (by omega) (by omega) nonneg
    grind


/-- Equal to 20rt times the unscaled price. -/
def price (r t x L : Int) := (7*r*t-4*L)*x

theorem jump {r t L x y z R p q w : Int}
    (h : Window r t x y z p q w) (el : L+q=z+p) (er : R+q=x+w) :
    price r t x L - price r t R z ≤ 20*r*t*(q-t) := by
  have d := deposit h
  have le : L=z+p-q := by omega
  have re : R=x+w-q := by omega
  rw [le,re]
  unfold energy at d
  unfold price
  grind

/-- Concatenation is by the actual width pair (R,z).  The integer cost
is the total mass minus 3rt per triple. -/
inductive Path (r t : Int) : Int → Int → Int → Int → Int → Prop
  | empty (x L : Int) : Path r t x L x L 0
  | step {x L y z R p q w u v cost : Int}
      (h : Window r t x y z p q w) (el : L+q=z+p) (er : R+q=x+w)
      (tail : Path r t R z u v cost) :
      Path r t x L u v (x+y+z-3*r*t+cost)

theorem telescope {r t x L u v cost : Int} (path : Path r t x L u v cost) :
    price r t x L - price r t u v ≤ 20*r*t*cost := by
  induction path with
  | empty => unfold price; grind
  | @step x L y z R p q w u v cost h el er _ ih =>
    have h₁ := jump h el er
    have eq := h.total
    have e : x+y+z-3*r*t=q-t := by grind
    rw [e]
    grind

theorem passage {r t x L u v cost e : Int} (path : Path r t x L u v cost)
    (hr : 16 ≤ r) (ht : 5 ≤ t) (hx : 2*x ≤ 3*r*t) (hl : 0 ≤ L)
    (huv : 0 ≤ u*v) (hstart : 2*x+L ≤ 3*r*t+e)
    (hend : 13*e+14*u < r*t+L) :
    0 < cost-x+r*t := by
  have hp := telescope path
  unfold price at hp
  have rt := Int.mul_pos (show 0 < r by omega) (show 0 < t by omega)
  have a := Int.mul_nonneg hl (show 0 ≤ 3*r*t-2*x by omega)
  have b := Int.mul_nonneg (show 0 ≤ r*t by omega)
    (show 0 ≤ 3*r*t+e-2*x-L by omega)
  have c := Int.mul_pos rt (show 0 < r*t+L-13*e-14*u by omega)
  apply Classical.byContradiction
  intro hn
  have := Int.mul_nonneg (show 0 ≤ r*t by omega) (show 0 ≤ -(cost-x+r*t) by omega)
  grind

private theorem turn {r t u y q : Int} (hr : 16 ≤ r) (ht : 5 ≤ t)
    (hq : q ≤ 2*t-3) (hu : u ≤ 2*r) (eq : y+2*u = (3*r-1)*t+1)
    (pair : y+q*u ≤ 2*r*q) : 65+14*u < r*t := by
  have s := Int.mul_nonneg (show 0 ≤ 2*r-u by omega) (show 0 ≤ 2*t-3-q by omega)
  have l : (2*t-5)*u ≤ (t-6)*r+t-1 := by grind
  have a : 0 ≤ 2*t*t-19*t+84 := by
    have := sq (4*t-19)
    grind
  have b := Int.mul_nonneg (show 0 ≤ r-16 by omega) a
  have c := sq (t-7)
  apply Classical.byContradiction
  intro hn
  have := Int.mul_nonneg (show 0 ≤ 2*t-5 by omega) (show 0 ≤ 65+14*u-r*t by omega)
  grind

/-- At the final cut u=v, the last side excess is 1.  No internal
assumption on p-q, on q>t or on (p,14,1) occurs. -/
theorem tied {r t x L u y q cost : Int} (path : Path r t x L u u cost)
    (hr : 16 ≤ r) (ht : 5 ≤ t) (hx : 2*x ≤ 3*r*t) (hl : 0 ≤ L)
    (hstart : 2*x+L ≤ 3*r*t+5) (hq : q ≤ 2*t-3) (hy : 0 < y)
    (hq' : 0 < q) (eq : y+2*u=(3*r-1)*t+1) (pair : y+q*u ≤ 2*r*q) :
    0 < cost-x+r*t := by
  have hu : u ≤ 2*r := Int.le_of_mul_le_mul_left (by grind) hq'
  have := turn hr ht hq hu eq pair
  exact passage path hr ht hx hl (sq u) hstart (by omega)

#print axioms deposit
#print axioms jump
#print axioms telescope
#print axioms passage
#print axioms tied
end Bilinear

