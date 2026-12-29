import TideCurve
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

def row (r A B j : Int) := 6*A≤j*(5*r-7) ∧ 6*(B+16-j)≤(10-j)*(5*r-7)
def plate (r A B : Int) : Prop :=
    4*(A+B)≤33*r-86 ∨ row r A B 5 ∨ row r A B 6 ∨ row r A B 7 ∨ row r A B 8 ∨ row r A B 9

theorem redArea (s : Step r L x y z R p q w) (u : p+q+w<27) (d : L≤x) : plate r x L := by
  obtain ⟨a,b,c⟩ := lowTotal s (by omega)
  have hr:=s.hr;have hp:=s.hp;have hw:=s.hw
  have hl:=s.hL;have hz:=s.hz;have hx:=s.hx
  have l:=s.left;have h:=s.first;have t:=s.triple
  have v : 0≤2*r*q-y := by
    by_cases g : 2*r*q-y<0
    · have := Int.mul_pos hp (show 0<y-2*r*q by omega)
      have := Int.mul_pos s.hq hx;grind
    omega
  have f := s.last
  have m : q*(x+z)≤(26-q)*(2*r*q-y) := by
    have := Int.mul_nonneg (show 0≤26-q-p-w by omega) v
    grind
  by_cases j : q=16
  · subst q
    have z' : 16*z≤(10-p)*(2*r*16-y) := by
      have := Int.mul_nonneg (show 0≤10-p-w by omega) v
      grind
    unfold plate row
    rcases (show (p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9) by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  left
  rcases (show (q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24) by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem tile (hr : 16≤r) (hb : 1≤B) (h : B≤A) (d : plate r A B) :
    curve r A-curve r B≤T r A B := by
  unfold plate row at d
  unfold T wall curve
  rcases d with h|h|h|h|h|h <;> grind (branches := 17000)

end E612.Tide
