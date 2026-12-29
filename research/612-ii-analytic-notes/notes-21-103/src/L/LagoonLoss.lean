import LagoonGain
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

def hard (p q w : Int) := q=14 ∧ w=1

theorem level (s : Step r L x y z R p q w) (u : p+q+w≤26) :
    ∀ c d, 0≤c → d*r<c*x → d*(q-p-w)<c*p*(2*q-27) := by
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
  have g : ∀ c d, 0≤c → c*p*(2*q-27)≤d*(q-p-w) → c*x≤d*r := by
    intro c d cp ge
    have := Int.mul_le_mul_of_nonneg_right ge (show 0≤r by omega)
    have := Int.mul_le_mul_of_nonneg_left b cp
    have := Int.mul_nonneg (Int.mul_nonneg cp (show 0≤p by omega)) (show 0≤q-9 by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q-p-w by omega)
    grind

  intro c d h j
  by_cases f : c*p*(2*q-27)≤d*(q-p-w)
  · have := g c d h f;omega
  omega

theorem narrow (s : Step r L x y z R p 14 1) (u : p+14+1≤26) :
    due p 14 1≤slope r x L*(p+14+1-27) := by
  have b:=upperSlope (x:=x) s.hr s.hL
  have d:=level s u
  have :=s.hp;have :=s.first;have :=s.left;have :=s.triple;have :=s.hr;have :=s.hL
  have pay : ∀ i : Int, slope r x L≤i → due p 14 1 ≤ i*(p+14+1-27) →
      due p 14 1≤slope r x L*(p+14+1-27) :=
    fun i j t => Int.le_trans t (Int.mul_le_mul_of_nonpos_right j (by omega))
  unfold due at pay
  by_cases a : p=11
  · subst p
    have :=d 2 11 (by omega)
    exact pay 150 (b.2.1 (by omega) (by unfold arch;omega)) (by omega)
  by_cases f : p=10
  · subst p
    have :=d 3 10 (by omega)
    exact pay 126 (b.2.2.1 (by unfold wall;omega)) (by omega)
  by_cases v : p=9
  · have :=d 4 9 (by omega)
    exact pay 118 (b.2.2.2.1 (by omega)) (by omega)
  by_cases m : 7≤p
  · have :=d 5 8 (by omega)
    exact pay 111 (b.2.2.2.2.1 (by omega)) (by omega)
  have :=d 1 1 (by omega)
  exact pay 102 (b.2.2.2.2.2 (by omega)) (by omega)

theorem other (s : Step r L x y z R p q w) (u : p+q+w≤26) (d : ¬hard p q w) :
    due p q w≤slope r x L*(p+q+w-27) := by
  have b:=upperSlope (x:=x) s.hr s.hL
  have t:=level s u
  have :=s.hp;have :=s.hw;have :=s.hr;have :=s.hL;have :=lowTotal s (by omega)
  have pay : ∀ i : Int, slope r x L≤i → due p q w ≤ i*(p+q+w-27) →
      due p q w≤slope r x L*(p+q+w-27) :=
    fun i j t => Int.le_trans t (Int.mul_le_mul_of_nonpos_right j (by omega))
  unfold due at pay
  unfold hard at d
  by_cases e : 11*r<2*x
  · apply pay 270 (bounds s.hr s.hL).2.1
    have :=t 2 11 (by omega) e
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega)
      with rfl|rfl|rfl|rfl|rfl|l <;> first | omega | by_cases a : w=1 <;> omega
  by_cases f : 10*r<3*x
  · apply pay 174 (b.1 (by omega))
    have :=t 3 10 (by omega) f
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ 18≤q by omega)
      with rfl|rfl|rfl|rfl|l <;> first | omega | by_cases a : w=1 <;> omega
  by_cases h : 0<wall r x L
  · apply pay 150 (b.2.1 (by omega) (by unfold arch;omega))
    have :=t 4 9 (by omega) ((orderFlags s.hr s.hL).2.1 h)
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ 17≤q by omega)
      with rfl|rfl|rfl|l <;> first | omega | by_cases a : w=1 <;> omega
  by_cases v : 9*r<4*x
  · apply pay 126 (b.2.2.1 (by omega))
    have :=t 4 9 (by omega) v
    rcases (show q=14 ∨ q=15 ∨ 16≤q by omega) with rfl|rfl|l <;> omega
  apply pay 118 (b.2.2.2.1 (by omega))
  omega

theorem lose (s : Step r L x y z R p q w) (u : p+q+w≤26) :
    due p q w≤slope r x L*(p+q+w-27) := by
  by_cases a : hard p q w
  · obtain ⟨rfl,rfl⟩:=a; exact narrow s u
  exact other s u a
end E612.Lagoon
