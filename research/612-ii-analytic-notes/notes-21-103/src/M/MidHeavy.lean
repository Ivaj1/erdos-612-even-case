import MidPrices
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}


def full (r A B : Int) : Prop := A+B+9<14*r ∧ 2*A+B<27*r-9 ∧ A+2*B<27*r-9

structure Jump (r L x y z R p q w : Int) : Prop extends Window 9 r L x y z R p q w where
  near : full r x L
  far : full r R z

theorem undo (s : Jump r L x y z R p q w) : Jump r R z y x L w q p :=
  by
  have a := s.far;have b := s.near
  refine ⟨flip s.toWindow,?_,?_⟩ <;> unfold full at * <;> omega

def low (p q w : Int) : Prop :=
  7≤q ∧ (q=7 → 99≤p+w) ∧ (q=8 → 38≤p+w) ∧ (q=9 → 26≤p+w) ∧ (q=10 → 21≤p+w)

theorem below (s : Jump r L x y z R p q w) : low p q w := by
  have a := s.triple; have b := s.left; have e := s.near;unfold full at e
  have := s.hr; have := s.hx;have := s.hp; have := s.hq
  have := s.first; have := s.last
  have j := Int.mul_pos s.hq s.hx
  have f : 0<2*r*q-y := by
    by_cases k : 2*r*q≤y
    · have := Int.mul_nonneg (show 0≤p by omega) (show 0≤y-2*r*q by omega)
      grind
    omega
  have i : 7≤q := by
    by_cases k : q≤6
    · have := Int.mul_le_mul_of_nonneg_left k (show 0≤2*r by omega); omega
    omega
  have lim {l : Int} (h : p+w≤l) : q*(x+z)≤l*(2*r*q-y) := by
    have := Int.mul_le_mul_of_nonneg_right h (show 0≤2*r*q-y by omega)
    grind
  unfold low
  refine ⟨i,?_,?_,?_,?_⟩ <;> intro h <;> subst q
  · by_cases k : p+w≤98
    · have := lim k;omega
    omega
  · by_cases k : p+w≤37
    · have := lim k;omega
    omega
  · by_cases k : p+w≤25
    · have := lim k;omega
    omega
  · by_cases k : p+w≤20
    · have := lim k;omega
    omega

theorem walls (s : Jump r L x y z R p q w) :
    (q=8 → w=1 → 42≤p+w) ∧ (q=8 → w=2 → 39≤p+w) ∧ (q=9 → w=1 → 27≤p+w) := by
  have a := s.triple; have b := s.left; have e := s.near;unfold full at e
  have := s.hr; have := s.hx;have := s.hp; have := s.hq
  have := s.first; have := s.last
  have j := below s;unfold low at j
  refine ⟨?_,?_,?_⟩ <;> intro h g <;> subst q <;> subst w
  · by_cases k : p≤40
    · rcases (show p=37 ∨ p=38 ∨ p=39 ∨ p=40 by omega) with rfl|rfl|rfl|rfl <;> omega
    omega
  · by_cases k : p≤36
    · have : p=36 := by omega
      subst p;omega
    omega
  · by_cases k : p≤25
    · have : p=25 := by omega
      subst p;omega
    omega

def half (u v m : Int) : Prop :=
  3*u+v≤26*m ∧ 9*u-13*v≤46*m ∧ 27*u-71*v≤146*m ∧
  27*u-185*v≤260*m ∧ 3*u-25*v≤34*m ∧ -19*v≤22*m

def hull (u v m : Int) : Prop := half u v m ∧ half (-u) v m

theorem facets (s : Jump r L x y z R p q w) (e : 29≤p+q+w) :
    half (p-w) (2*q-p-w) (p+q+w-27) := by
  have k := below s; have b := walls s
  have := s.hp;have := s.hw
  unfold half;unfold low at k
  by_cases j : q≤10
  · rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 by omega) with rfl|rfl|rfl|rfl <;> omega
  omega

theorem polytope (s : Jump r L x y z R p q w) (e : 29≤p+q+w) :
    hull (p-w) (2*q-p-w) (p+q+w-27) := by
  have l := facets s e
  have h := facets (undo s) (by omega)
  unfold hull half;unfold half at *
  omega

end E612.Mid
