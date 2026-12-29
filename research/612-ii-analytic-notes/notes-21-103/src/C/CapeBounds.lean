import ThreeTools
namespace E612.Cape
set_option maxHeartbeats 28000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def lit (r x y : Int) : Prop := 7*(x+y)≤75*r ∧ 2*x+y≤21*r-7 ∧ x+2*y≤21*r-7
def cost (r p q w : Int) := r*(p+q+w-21)+7-q
structure Step (r L x y z R p q w : Int) : Prop where
  hr : 100≤r
  hL : 1≤L
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hR : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=21*r-7+q
  left : L+q=z+p
  right : R+q=x+w
  first : q*x+p*y≤2*r*p*q
  last : q*z+w*y≤2*r*q*w
  start : lit r x L
  finish : lit r R z

theorem flip (a : Step r L x y z R p q w) : Step r R z y x L w q p := by
  rcases a with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,aa,bb⟩
  unfold lit at aa bb
  constructor <;> try unfold lit
  all_goals grind

theorem low (s : Step r L x y z R p q w) :
    6≤q ∧ (p+q+w≤27 → 8≤q) ∧ (p+q+w≤23 → 9≤q) ∧ (p+q+w≤21 → 11≤q) := by
  have hr := s.hr;have hx := s.hx;have hz := s.hz;have ht := s.triple
  have hp := s.hp;have hw := s.hw;have hq := s.hq
  have h := s.start;have f := s.finish;unfold lit at h f
  have e := s.left;have g := s.right
  have a := s.first;have b := s.last
  have u : 0≤2*r*q-y := by
    by_cases k : 2*r*q<y
    · have := Int.mul_pos hp (show 0<y-2*r*q by omega)
      have := Int.mul_pos hq hx;grind
    omega
  have m : 6≤q := by
    by_cases v : q≤5
    · have := Int.mul_le_mul_of_nonneg_left v (show 0≤2*r by omega);omega
    omega
  have bound (c : Int) (v : p+w≤c) : q*(x+z)≤c*(2*r*q-y) := by
    have := Int.mul_nonneg (show 0≤c-p-w by omega) u
    grind
  have a0 : p+q+w≤27 → 8≤q := by
    intro l
    by_cases k : q=6
    · have := bound 21 (by omega);subst q;omega
    by_cases k : q=7
    · by_cases j : p+w≤19
      · have := bound 19 j;subst q;omega
      have := bound 20 (by omega);subst q;omega
    omega
  have a1 : p+q+w≤23 → 9≤q := by
    intro l
    by_cases k : q=8
    · by_cases j : p+w≤14
      · have := bound 14 j;subst q;omega
      have := bound 15 (by omega);subst q;omega
    omega
  refine ⟨m,a0,a1,?_⟩
  intro l
  by_cases k : q=9
  · have := bound 12 (by omega);subst q;omega
  by_cases k : q=10
  · have := bound 11 (by omega);subst q;omega
  omega

theorem caps (s : Step r L x y z R p q w) (d : p+q+w≤21) :
    (q-p-w)*x≤p*((2*q-21)*r+7-q) ∧
    (q-p-w)*z≤w*((2*q-21)*r+7-q) := by
  have h := (low s).2.2.2 d
  have t := s.triple;have a := s.first;have b := s.last
  have hp := s.hp;have hw := s.hw
  have e := Int.mul_le_mul_of_nonneg_left b (show 0≤p by omega)
  have f := Int.mul_le_mul_of_nonneg_left a (show 0≤w by omega)
  have := Int.mul_le_mul_of_nonneg_left a (show 0≤q-w by omega)
  have := Int.mul_le_mul_of_nonneg_left b (show 0≤q-p by omega)
  have := congrArg (fun n => q*p*n) t
  have := congrArg (fun n => q*w*n) t
  constructor
  · apply Int.le_of_mul_le_mul_left (a:=q) _ (by omega)
    grind
  apply Int.le_of_mul_le_mul_left (a:=q) _ (by omega)
  grind

theorem basic (s : Step r L x y z R p q w) (d : p+q+w≤21) :
    x+z≤10*r-40 ∧ x≤9*r-36 ∧ (2*x≤9*(r-2+L) ∨ x≤6*r-2+2*L) ∧ 2≤q-p ∧
    (p+q+w<21 ∨ 4*(q-w)≤11*(q-p) ∨ (q-w≤3*(q-p) ∧ 2*x≤9*(r-2+L)) ∨ (p=9 ∧ q=11 ∧ w=1 ∧ z≤r-1 ∧ 2*x≤9*(r-2+L))) := by
  have h := (low s).2.2.2 d
  have hp := s.hp;have hw := s.hw;have hl := s.hL;have hz := s.hz
  have hr := s.hr;have hx := s.hx;have e := s.left
  have t := s.triple;have c := s.first;have f := s.last
  have a := (caps s d).1;have b := (caps s d).2
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 := by omega
  rcases (show q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 9000)

theorem plate (s : Step r L x y z R p q w) (d : p+q+w<21) :
    4*x≤21*r-35 ∧ x+z≤6*r-10 ∧ (7*x≤30*r+6*L+6 ∨ 5*x≤21*r+7*L) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw;have := s.hL;have := s.left
  have t := s.triple;have c := s.first;have f := s.last
  have q0 := (low s).2.2.2 (by omega)
  obtain ⟨a,b⟩ := caps s (by omega)
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 := by omega
  rcases (show q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 9000)
end E612.Cape
