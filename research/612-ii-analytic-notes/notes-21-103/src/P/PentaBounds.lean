import ThreeTools
namespace E612.Penta
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def lit (r x y : Int) : Prop := 2*(x+y)<15*r-5
def cost (r p q w : Int) := r*(p+q+w-15)+5-q
structure Step (r L x y z R p q w : Int) : Prop where
  hr : 9≤r
  hL : 1≤L
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hR : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=15*r-5+q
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
    4≤q ∧ (p+q+w≤18 → 6≤q) ∧ (p+q+w≤16 → 7≤q) ∧ (p+q+w≤15 → 8≤q) := by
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
  have m : 4≤q := by
    by_cases v : q≤3
    · have := Int.mul_le_mul_of_nonneg_left v (show 0≤2*r by omega);omega
    omega
  have bound (c : Int) (v : p+w≤c) : q*(x+z)≤c*(2*r*q-y) := by
    have := Int.mul_nonneg (show 0≤c-p-w by omega) u
    grind
  have a0 : p+q+w≤18 → 6≤q := by
    intro l
    by_cases k : q=4
    · have := bound 14 (by omega);subst q;omega
    by_cases k : q=5
    · have := bound 13 (by omega);subst q;omega
    omega
  have a1 : p+q+w≤16 → 7≤q := by
    intro l
    by_cases k : q=6
    · have := bound 10 (by omega);subst q;omega
    omega
  refine ⟨m,a0,a1,?_⟩
  intro l
  by_cases k : q=7
  · have := bound 8 (by omega);subst q;omega
  omega

theorem caps (s : Step r L x y z R p q w) (d : p+q+w≤15) :
    (q-p-w)*x≤p*((2*q-15)*r+5-q) ∧
    (q-p-w)*z≤w*((2*q-15)*r+5-q) := by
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

theorem basic (s : Step r L x y z R p q w) (d : p+q+w≤15) :
    x+z≤7*r-17 ∧ x≤6*r-12 ∧ 4*x-12*L≤15*r-7 ∧ 2≤q-p ∧ 2*(q-w)≤7*(q-p) := by
  have h := (low s).2.2.2 d
  have hp := s.hp;have hw := s.hw;have hl := s.hL;have hz := s.hz
  have hr := s.hr;have hx := s.hx;have e := s.left
  have a := (caps s d).1;have b := (caps s d).2
  have u := Int.mul_nonneg (show 0≤15-q-p-w by omega) (show 0≤x by omega)
  have v := Int.mul_nonneg (show 0≤15-q-p-w by omega) (show 0≤z by omega)
  have w0 := Int.mul_nonneg (show 0≤14-q-p by omega) (show 0≤r by omega)
  have v0 := Int.mul_nonneg (show 0≤15-q-p-w by omega) (show 0≤r by omega)
  have w5 := Int.mul_nonneg (show 0≤15-q-p-w by omega) (show 0≤(2*q-15)*r+5-q by
    have := Int.mul_nonneg (show 0≤2*q-16 by omega) (show 0≤r by omega);grind)
  have j : q*x ≤ (14-q)*(x+L+(2*q-15)*r+q-9) := by
    have t := s.triple;have c := s.first
    have := Int.mul_nonneg (show 0≤14-q-p by omega) (show 0≤x+L+(2*q-15)*r+q-9-p by
      have := Int.mul_nonneg (show 0≤2*q-16 by omega) (show 0≤r by omega);grind)
    have := Int.mul_nonneg (show 0≤p by omega) (show 0≤p+4 by omega)
    have := congrArg (fun n => p*n) e;have := congrArg (fun n => p*n) t
    grind
  rcases (show q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> grind

end E612.Penta
