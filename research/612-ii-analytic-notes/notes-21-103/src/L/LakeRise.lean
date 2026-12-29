import LakePair
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

def rate (r x : Int) : Int :=
  if 1*x≤1*r then 10 else
  if 3*x≤5*r then 11 else
  if 4*x≤9*r then 12 else
  if 3*x≤10*r then 13 else
  if 2*x≤11*r then 16 else
  if 2*x≤15*r then 22 else 41

theorem gains (s : Step r L x y z R p q w) (a : L≤x) (u : 27≤p+q+w) :
    0≤10*(q-p)-(q-w)+rate r x*(p+q+w-27) := by
  have b := low s;have hr := s.hr;have hp := s.hp;have hw := s.hw
  have d : 10≤rate r x := by unfold rate;(repeat' split) <;> omega
  have e := Int.mul_nonneg (show 0≤rate r x-10 by omega) (show 0≤p+q+w-27 by omega)
  rw [Int.sub_mul] at e
  by_cases z : 270≤19*q+11*w
  · omega
  have f := cliff s a
  by_cases g : q≤8
  · rcases (show q=7 ∨ q=8 by omega) with rfl|rfl <;> unfold rate <;> (repeat' split) <;> omega
  have gw : w≤q := by omega
  by_cases v : q=9
  · subst q
    have := flat s gw
    have m : 9*r≤x := by
      have := Int.mul_nonneg (show 0≤9-w by omega) (show 0≤x by have := s.hx;omega)
      apply Int.le_of_mul_le_mul_left _ hp
      grind
    unfold rate;(repeat' split) <;> omega
  have h : 10≤q := by omega
  have l : q≤13 := by omega
  unfold rate
  split
  · rename_i d
    have := line s h l gw (c:=1) (d:=1) (by omega) d
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> omega
  split
  · rename_i d
    have := line s h l gw (c:=3) (d:=5) (by omega) d
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> omega
  split
  · rename_i d
    have := line s h l gw (c:=4) (d:=9) (by omega) d
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> omega
  split
  · rename_i d
    have := line s h l gw (c:=3) (d:=10) (by omega) d
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> omega
  split
  · rename_i d
    have := line s h l gw (c:=2) (d:=11) (by omega) d
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> first | omega | by_cases jw : w=1 <;> omega
  split
  · rename_i d
    have := line s h l gw (c:=2) (d:=15) (by omega) d
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl <;> omega
  omega
end E612.Lake
