import ReefSharp
namespace E612.Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

def T (r A B : Int) := max 0 (A+B-9*r)
def F (r A : Int) :=
  min (360*A) (min (240*A+40*r) (min (180*A+100*r)
  (min (120*A+250*r) (min (72*A+442*r) (min (30*A+694*r) (919*r))))))

theorem size (s : Step r L x y z R p q w) (u : p+q+w≤26) :
    T r x L=0 ∧ T r R z=0 ∧ 2*x≤15*r ∧
    (2*(q-w)<3*(27-p-q-w) → 3*x≤r) ∧
    (q-w<2*(27-p-q-w) → x≤r) ∧
    (q-w<3*(27-p-q-w) → 2*x≤5*r) ∧
    (q-w<5*(27-p-q-w) → x≤4*r) ∧
    (q-w<12*(27-p-q-w) → x≤6*r) := by
  have a := (lowTotal s (by omega)).1
  have i :=s.first;have l :=s.last;have t :=s.triple
  have :=s.hx;have :=s.hz;have :=s.hp;have :=s.hw;have hr:=s.hr
  have el :=s.left;have er :=s.right
  have v : (2*q-27)*r+9-q≥0 := by
    have := Int.mul_le_mul_of_nonneg_right (show 1≤2*q-27 by omega) (show 0≤r by omega)
    by_cases g : q=14
    · subst q;omega
    have := Int.mul_le_mul_of_nonneg_right (show 3≤2*q-27 by omega) (show 0≤r by omega)
    grind
  have h : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    have := congrArg (fun n => (p+w)*n) t;grind
  have b : (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
    have := Int.mul_le_mul_of_nonneg_left h (show 0≤p by omega)
    have f : q*x≤p*(x+z+(2*q-27)*r+9-q) := by
      have := congrArg (fun n => p*n) t;grind
    have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  have sum : (2*q-26)*(x+z)≤(26-q)*((2*q-27)*r+9-q) := by
    have := Int.mul_nonneg (show 0≤26-p-q-w by omega) (show 0≤x+z+(2*q-27)*r+9-q by omega)
    grind
  have f : (2*q-26)*x≤(25-q)*((2*q-27)*r+9-q) := by
    have := Int.mul_nonneg (show 0≤26-p-q-w by omega) (show 0≤x by omega)
    have := Int.mul_nonneg (show 0≤25-q-p by omega) v
    grind
  have g : ∀ c d, 0≤c → c*p*(2*q-27)≤d*(q-p-w) → c*x≤d*r := by
    intro c d cp ge
    have := Int.mul_le_mul_of_nonneg_right ge (show 0≤r by omega)
    have := Int.mul_le_mul_of_nonneg_left b cp
    have := Int.mul_nonneg (Int.mul_nonneg cp (show 0≤p by omega)) (show 0≤q-9 by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q-p-w by omega)
    grind
  have cm : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 := by omega
  have g1 : ∀ c, c*p*(2*q-27)≤q-p-w → 0≤c → c*x≤r := by
    intro c b d
    have := g c 1 d (by omega)
    omega
  have g2 : ∀ d, p*(2*q-27)≤d*(q-p-w) → x≤d*r := by
    intro d b
    have := g 1 d (by omega) (by rw [Int.one_mul];exact b)
    omega
  have g3 : p*(2*q-27)≤q-p-w → x≤r := by
    intro fg
    have := g2 1 (by omega)
    omega
  have jby : p+q+w=26 ∨ p+q+w≤25 := by omega
  clear s i l t b h
  refine ⟨?_,?_,?_,fun t => g1 3 ?_ (by omega),fun t => g3 ?_,fun t => g 2 5 (by omega) ?_,fun t => g2 4 ?_,fun t => g2 6 ?_⟩
  all_goals try unfold T
  all_goals rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | (rcases jby with jby|jby <;> first | omega | (by_cases jw : w=1 <;> omega))

theorem lossPay (s : Step r L x y z R p q w) (u : p+q+w≤26) :
    F r R-F r x≤360*(p+q+w-27) := by
  obtain ⟨_,_,a,b,c,d,e,f⟩ := size s u
  have := s.right;have := s.hr;have := s.hp
  have := lowTotal s (by omega)
  unfold F
  omega
end E612.Bank
