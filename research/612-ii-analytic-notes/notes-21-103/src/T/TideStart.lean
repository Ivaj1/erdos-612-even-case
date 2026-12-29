import WaterSum
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}
def lit (r x y : Int) : Prop := 2*(x+y)<27*r-9
def cost (r p q w : Int) := r*(p+q+w-27)+9-q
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

theorem flip (a : Step r L x y z R p q w) : Step r R z y x L w q p := by
  rcases a with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,aa,bb⟩
  unfold lit at aa bb
  constructor <;> try unfold lit
  all_goals grind

theorem low (s : Step r L x y z R p q w) :
    7≤q ∧ (q=7 → 99≤p+w) ∧ (q=8 → 38≤p+w) ∧ (q=9 → 26≤p+w) ∧ (q=10 → 21≤p+w) ∧ (q=11 → 18≤p+w) ∧ (q=12 → 16≤p+w) ∧ (q=13 → 15≤p+w) := by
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
  have m : 7≤q := by
    by_cases v : q≤6
    · have := Int.mul_le_mul_of_nonneg_left v (show 0≤2*r by omega);omega
    omega
  have bound (c : Int) (v : p+w≤c) : q*(x+z)≤c*(2*r*q-y) := by
    have := Int.mul_nonneg (show 0≤c-p-w by omega) u
    grind
  refine ⟨m,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    by_cases g : p+w≤98
    · have := bound 98 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤37
    · have := bound 37 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤25
    · have := bound 25 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤20
    · have := bound 20 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤17
    · have := bound 17 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤15
    · have := bound 15 g;omega
    omega
  · rintro rfl
    by_cases g : p+w≤14
    · have := bound 14 g;omega
    omega

theorem lowTotal (s : Step r L x y z R p q w) (u : p+q+w≤27) : 14≤q ∧ 2≤q-p ∧ 2≤q-w := by
  have := low s;have :=s.hp;have :=s.hw;omega

theorem caps (s : Step r L x y z R p q w) (d : p+q+w≤27) :
    (q-p-w)*x≤p*((2*q-27)*r+9-q) ∧
    (q-p-w)*z≤w*((2*q-27)*r+9-q) := by
  have h := lowTotal s d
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


end E612.Tide
