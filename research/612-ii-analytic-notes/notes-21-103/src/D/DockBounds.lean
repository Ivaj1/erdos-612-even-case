import ThreeTools
namespace E612.Dock
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def lit (r x y : Int) : Prop := 2*(x+y)<18*r-6
def cost (r p q w : Int) := r*(p+q+w-18)+6-q
structure Step (r L x y z R p q w : Int) : Prop where
  hr : 3≤r ∧ r≤15
  hL : 1≤L
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hR : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=18*r-6+q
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
    5≤q ∧ (p+q+w≤23 → 7≤q) ∧ (p+q+w≤19 → 8≤q) ∧ (p+q+w≤18 → 10≤q) := by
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
  have m : 5≤q := by
    by_cases v : q≤4
    · have := Int.mul_le_mul_of_nonneg_left v (show 0≤2*r by omega);omega
    omega
  have bound (c : Int) (v : p+w≤c) : q*(x+z)≤c*(2*r*q-y) := by
    have := Int.mul_nonneg (show 0≤c-p-w by omega) u
    grind
  have a0 : p+q+w≤23 → 7≤q := by
    intro l
    by_cases k : q=5
    · have := bound 18 (by omega);subst q;omega
    by_cases k : q=6
    · subst q;by_cases c : p+w≤16
      · have := bound 16 c;omega
      have := bound 17 (by omega);omega
    omega
  have a1 : p+q+w≤19 → 8≤q := by
    intro l
    by_cases k : q=7
    · have := bound 12 (by omega);subst q;omega
    omega
  refine ⟨m,a0,a1,?_⟩
  intro l
  by_cases k : q=8
  · have := bound 10 (by omega);subst q;omega
  by_cases k : q=9
  · have := bound 9 (by omega);subst q;omega
  omega

theorem caps (s : Step r L x y z R p q w) (d : p+q+w≤18) :
    (q-p-w)*x≤p*((2*q-18)*r+6-q) ∧
    (q-p-w)*z≤w*((2*q-18)*r+6-q) := by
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

theorem basic (s : Step r L x y z R p q w) (d : p+q+w≤18) :
    4≤r ∧ x+L≤8*r-19 ∧ x≤7*r-14 ∧ (r=4 → x≤10) ∧ (r=5 → x≤18) ∧ (5*x-6*L≤24*r ∨ 3*x-7*L≤14*r-7) ∧ 3≤q-p ∧ q-w≤3*(q-p) := by
  have h := (low s).2.2.2 d
  have hp := s.hp;have hw := s.hw;have hl := s.hL;have hz := s.hz
  have hr := s.hr;have hx := s.hx;have e := s.left;have := s.hR;have := s.right
  have t := s.triple;have c := s.first;have f := s.last
  have a := (caps s d).1;have b := (caps s d).2
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 := by omega
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 4000)

theorem border (s : Step r L x y z R p q w) (d : p+q+w≤18) (ord : L≤x) :
    (x+L≤8*r-22 → (r=4 → (x+L-8*r+22)+L≤4*r-14) ∧
      (r=5 → 2*(x+L-8*r+22)+L≤4*r-14) ∧
      (6≤r → 3*(x+L-8*r+22)+L≤4*r-14)) ∧
    (x+L=8*r-21 → L≤3*r-11) ∧ (x+L=8*r-20 → L≤2*r-8) ∧ (x+L=8*r-19 → L≤r-5) := by
  have h := (low s).2.2.2 d
  have hp := s.hp;have hw := s.hw;have hl := s.hL;have hz := s.hz
  have hr := s.hr;have hx := s.hx;have e := s.left;have := s.hR;have := s.right
  have t := s.triple;have c := s.first;have f := s.last
  have a := (caps s d).1;have b := (caps s d).2
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 := by omega
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try omega
  all_goals rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end E612.Dock
