import SweepGate
import ArcRise
namespace E612.Sweep
open Seams
set_option maxHeartbeats 2600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F : Int}

theorem outside (s : Step r L x y z R p q w) (d : p+q+w<27)
    (b : 7*(r-1)<x) :
    (p=10 ∧ q=15 ∧ w=1 ∧ 2*x≤15*(r-2)) ∨
    (p=9 ∧ q=16 ∧ w=1 ∧ 2*x≤15*r-21) := by
  have hp := s.hp;have hw := s.hw
  have hr := s.hr;have hx := s.hx;have hz := s.hz
  have l := (peak s d).1
  by_cases h : q≤18
  · have a := Slice.cap s d h
    unfold Slice.Cap at a
    have b0 := Int.mul_nonneg (show 0≤26-p-q-w by omega) (show 0≤x by omega)
    have c := Int.mul_nonneg (show 0≤25-q-p by omega) (show 0≤r-1 by omega)
    have l0 : (p=10 ∧ q=15 ∧ w=1) ∨ (p=9 ∧ q=16 ∧ w=1) := by
      have e := Int.mul_nonneg (show 0≤2*q-26 by omega) (show 0≤x-7*(r-1)-1 by omega)
      by_cases k : p≤24-q
      · have f := Int.mul_nonneg (show 0≤24-q-p by omega) (show 0≤r-1 by omega)
        rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 by omega) with rfl|rfl|rfl|rfl|rfl <;> grind
      rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 by omega) with rfl|rfl|rfl|rfl|rfl <;> grind
    have m := s.first;have n := s.last;have t := s.triple
    rcases l0 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have i := (sum_pair s).2.2.2
  have hs : x+z≤(p+w)*(r-1) := by
    have := Int.mul_nonneg (show 0≤q-18 by omega) (show 0≤p+w by omega)
    have c := Int.mul_nonneg (show 0≤26-p-q-w by omega) (show 0≤r-1 by omega)
    have v := Int.mul_le_mul_of_nonneg_left (show q-18≤r-1 by omega) (show 0≤p+w by omega)
    by_cases u : x+z>(p+w)*(r-1)
    · have := Int.mul_pos (show 0<q-p-w by omega) (show 0<x+z-(p+w)*(r-1) by omega)
      have := Int.mul_nonneg (show 0≤p+w by omega) c
      grind
    omega
  have := Int.mul_nonneg (show 0≤7-p-w by omega) (show 0≤r-1 by omega)
  grind

theorem returns (s : Step r L x y z R p q w) (d : 28≤p+q+w) :
    max 0 (R-x)+max 0 (L-z)≤3*(p+q+w-27) := by
  have u := s.left;have v := s.right;have hp := s.hp;have hw := s.hw
  by_cases c : q≤12
  · have := Slice.lowSum s c;omega
  omega

theorem wing (s : Step r L x y z R p q w) (b : 7*(r-1)<x) :
    2*(if p+q+w≤27 then 1 else 0 : Int)≤3*(p+q+w-27)+z-L ∧
    2*(if p+q+w<27 then 0 else 1 : Int)≤5*(p+q+w-27)+z-L := by
  have u := s.left;have hw := s.hw
  by_cases e : p+q+w<27
  · have := outside s e b;split <;> omega
  by_cases a : p+q+w=27
  · have := (minimum_cap s).1 (by omega);split <;> omega
  have := returns s (by omega)
  split <;> omega

end E612.Sweep
