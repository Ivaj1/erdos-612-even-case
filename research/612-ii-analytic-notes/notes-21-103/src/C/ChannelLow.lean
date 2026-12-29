import ChannelPoint
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}


theorem cap (s : Window t r L x y z R p q w) (h : p+q+w<3*t) :
    (q-p-w)*x≤p*((2*q-3*t)*r+t-q) ∧
    (q-p)*x≤p*((2*q-3*t)*r+t-p+L) ∧ R≤x ∧ L≤z := by
  have := enough s (by omega);unfold Mid.legal at this
  have k := project s (by omega)
  have e := congrArg (fun a => a*p) s.triple
  have := congrArg (fun a => a*p) s.left
  have :=s.right; have :=s.left;have :=s.first
  grind

theorem widths (s : Window t r L x y z R p q w) (h : p+q+w<3*t) :
    2*x<wall t r ∧
    (t=7 → 4*x≤21*r) ∧ (t=8 → 5*x≤32*r) ∧ (t=9 → 2*x≤15*r-21) := by
  obtain ⟨a,b,u,v⟩ := cap s h
  have hp:=s.hp;have hw:=s.hw;have hx:=s.hx;have hr:=s.hr
  have l:=enough s (by omega);unfold Mid.legal at l
  have k : (2*q-3*t+1)*x≤(3*t-2-q)*((2*q-3*t)*r+t-q) := by
    have := Int.mul_nonneg (show 0≤3*t-1-p-q-w by omega) (show 0≤x by omega)
    have := Int.mul_nonneg (show 0≤2*q-3*t-1 by omega) (show 0≤r by omega)
    have eq : 0≤(2*q-3*t)*r+t-q := by grind
    have := Int.mul_nonneg (show 0≤3*t-2-q-p by omega) eq
    grind
  have t0:=(range s).1
  clear s a b
  unfold wall
  rcases t0 with rfl|rfl|rfl <;>
    rcases (show q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

theorem shapes (s : Window 9 r L x y z R p q w) (h : p+q+w<27) :
    x≤7*r ∨
    (p=10 ∧ q=15 ∧ w=1 ∧ x≤6*r-2+2*L) ∨
    (p=9 ∧ q=16 ∧ w=1 ∧ 7*x≤45*r+9*L) := by
  have ht:=s.triple;have hx:=s.hx;have hr:=s.hr;have hp:=s.hp;have hw:=s.hw
  have l:=enough s (by omega);unfold Mid.legal at l
  obtain ⟨a,b,u,v⟩ := cap s (by omega)
  have k : (2*q-3*9+1)*x≤p*((2*q-3*9)*r+9-q) := by
    have := Int.mul_nonneg (show 0≤26-p-q-w by omega) (show 0≤x by omega)
    grind
  have i : 0≤(2*q-3*9)*r+9-q := by
    have := Int.mul_nonneg (show 0≤2*q-3*9-1 by omega) (show 0≤r by omega);grind
  have j := Int.mul_le_mul_of_nonneg_right (show p≤25-q by omega) i
  by_cases e : p=25-q
  · have : w=1 := by omega
    rw [e] at b k
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have g := Int.mul_le_mul_of_nonneg_right (show p≤24-q by omega) i
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
end E612.Channel
