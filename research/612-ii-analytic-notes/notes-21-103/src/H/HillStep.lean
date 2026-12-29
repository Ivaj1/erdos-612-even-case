import BeamPath
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def goal (r : Int) := min (2*r+118) (4*r+41)
def cut (r A B : Int) := 27*r-9-2*A-2*B+min B (r+1)
def toll (r A B : Int) := max 0 (goal r-cut r A B)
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
  start : sector r x L
  finish : sector r R z

theorem flip (a : Step r L x y z R p q w) : Step r R z y x L w q p := by
  rcases a with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,aa,bb⟩
  unfold sector at aa bb
  constructor <;> try unfold sector
  all_goals grind


theorem low (s : Step r L x y z R p q w) :
    7≤q ∧ (q=7 → 99≤p+w) ∧ (q=8 → 38≤p+w) ∧ (q=9 → 26≤p+w) ∧ (q=10 → 21≤p+w) ∧ (q=11 → 18≤p+w) ∧ (q=12 → 16≤p+w) ∧ (q=13 → 15≤p+w) := by
  have := s.finish;have := s.right;have := s.hw;have := s.triple
  unfold sector at *
  exact Link.low s.hr s.hx s.hz s.triple s.hp s.hq s.hw (by omega) s.first s.last

theorem lowTotal (s : Step r L x y z R p q w) (u : p+q+w≤27) : 14≤q ∧ 2≤q-p ∧ 2≤q-w := by
  have := low s;have :=s.hp;have :=s.hw;omega

theorem free (s : Step r L x y z R p q w) (u : p+q+w≤27) :
    toll r x L=0 := by
  obtain ⟨a,b,c⟩ := lowTotal s u
  have hr:=s.hr;have hp:=s.hp;have hw:=s.hw
  have hl:=s.hL;have hz:=s.hz;have hx:=s.hx
  have l:=s.left;have h:=s.first;have t:=s.triple
  have m : q*(x+z)≤(27-q)*(2*r*q-y) := by
    have f := s.last
    have v : 0≤2*r*q-y := by
      by_cases g : 2*r*q-y<0
      · have := Int.mul_pos hp (show 0<y-2*r*q by omega)
        have := Int.mul_pos s.hq hx;grind
      omega
    have := Int.mul_nonneg (show 0≤27-q-p-w by omega) v
    grind
  have g : 14*r≤q*r := Int.mul_le_mul_of_nonneg_right a (by omega)
  have j := s.right;have :=s.hR
  have f := Int.mul_nonneg (show 0≤26-q-p by omega)
    (show 0≤x+L+2*(q*r)-27*r+9-p-(26-q) by omega)
  have last : q*x≤(26-q)*(x+L+(2*q-27)*r+9-(26-q)) := by
    have := congrArg (fun n => p*n) t;have := congrArg (fun n => p*n) l;grind

  unfold toll cut goal
  rcases (show (q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25) by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem more (s : Step r L x y z R p q w) (u : 28≤p+q+w) :
    toll r x L-toll r R z ≤25*(p+q+w-27) := by
  have b := s.right;have l:=s.left;have hw:=s.hw;have hr:=s.hr
  have lo := low s
  have b1 : p+q+w=28 → 13≤p-w → L≤r+1 := by
    intro t f
    have := s.last
    have j := s.finish
    unfold sector at j
    have := s.triple
    have eq : w=1 := by omega
    have := s.last
    rw [eq] at this
    rcases (show q=12 ∨ q=13 by omega) with rfl|rfl <;> omega
  unfold toll cut
  omega

end E612.Hill
