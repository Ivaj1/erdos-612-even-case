import ThreeTools
namespace E612.Mini
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def lit (r x y : Int) : Prop := 2*(x+y)<15*r-5
def cost (r p q w : Int) := r*(p+q+w-15)+5-q
structure Step (r L x y z R p q w : Int) : Prop where
  hr : 4≤r
  ru : r≤8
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
  rcases a with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,aa,bb⟩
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


theorem extra (s : Step r L x y z R p q w) (d : p+q+w≤20) : 5≤q := by
  have hr := s.hr;have q0 := low s
  by_cases c : q=4
  · subst q
    have v := s.start;unfold lit at v
    have y0 := s.triple;have i := s.first;have j := s.last
    have := s.left;have := s.hp;have := s.hw
    have r0 : y≤8*r := by
      by_cases l : 8*r<y
      · have := Int.mul_pos s.hp (show 0<y-8*r by omega)
        have := s.hx;grind
      omega
    have := Int.mul_nonneg (show 0≤16-p-w by omega) (show 0≤8*r-y by omega)
    grind
  omega

def top (r : Int) := if r≤5 then 8*r-3 else 18*r-55
def ax (r : Int) := if r≤5 then 32 else 48
def byy (r : Int) := if r≤5 then 128 else 96
def reserve (r A B : Int) := max 0 (32*top r-ax r*A-byy r*B)
def chip (r A B : Int) := min (14*(A-B)) (max 0 (90*r-406-8*A-28*B))
def face (r A B : Int) := 32*(A-B)+(if r≤6 then 0 else r*chip r A B)
def wedge (r A B : Int) := min (face r A B) (reserve r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem arms (hr : 4≤r) (b : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤(14*r+32)*(A-B) ∧ wedge r A B≤reserve r A B := by
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤chip r A B by unfold chip;omega)
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤14*(A-B)-chip r A B by unfold chip;omega)
  unfold wedge face reserve;grind

theorem symm (hr : 4≤r) (A B : Int) : tent r A B= -tent r B A := by
  have := arms hr (show A≤A by omega)
  unfold tent
  split <;> split
  · have : A=B := by omega
    subst B;omega
  all_goals omega

end E612.Mini
