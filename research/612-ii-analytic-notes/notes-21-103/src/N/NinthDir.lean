import NinthBase
namespace E612.Ninth
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

structure Limits (q m : Int) : Prop where
  bot : 7≤q
  l8 : m≤25 → 8≤q
  l9 : m≤8 → 9≤q
  l10 : m≤3 → 10≤q
  l11 : m≤1 → 11≤q
  l13 : m≤0 → 13≤q
theorem short (s : Step r L x y z R p q w) : Limits q (p+q+w-24) := by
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
  have q6 : 6≤q := by
    by_cases v : q≤5
    · have := Int.mul_le_mul_of_nonneg_left v (show 0≤2*r by omega);omega
    omega
  have bound (c : Int) (v : p+w≤c) : q*(x+z)≤c*(2*r*q-y) := by
    have := Int.mul_nonneg (show 0≤c-p-w by omega) u
    grind

  have m : 7≤q := by
    by_cases k : q=6
    · subst q;have := bound 6 (by omega);omega
    omega
  have a0 : p+q+w-24≤25 → 8≤q := by
    intro l
    by_cases k : q=7
    · subst q
      by_cases e : p+w≤41
      · have := bound 41 e;omega
      have := bound 42 (by omega);omega
    omega
  have a1 : p+q+w-24≤8 → 9≤q := by
    intro l
    by_cases k : q=8
    · subst q
      by_cases e : p+w≤23
      · have := bound 23 e;omega
      have := bound 24 (by omega);omega
    omega
  have a2 : p+q+w-24≤3 → 10≤q := by
    intro l
    by_cases k : q=9
    · subst q
      by_cases e : p+w≤17
      · have := bound 17 e;omega
      have := bound 18 (by omega);omega
    omega
  have a3 : p+q+w-24≤1 → 11≤q := by
    intro l
    by_cases k : q=10
    · subst q
      by_cases e : p+w≤14
      · have := bound 14 e;omega
      have := bound 15 (by omega);omega
    omega
  refine ⟨m,a0,a1,a2,a3,?_⟩
  intro l
  by_cases k : q=11
  · have := bound 13 (by omega);subst q;omega
  by_cases k : q=12
  · have := bound 12 (by omega);subst q;omega
  omega

theorem special (a : Limits q m) (e : m=p+q+w-24) (h : 1≤m) (u : 1≤p) (v : 1≤w) :
    (p=13 ∧ q=11 ∧ w=1) ∨ (p=12 ∧ q=11 ∧ w=2) ∨ (p=15 ∧ q=10 ∧ w=1) ∨
    (p=14 ∧ q=10 ∧ w=2) ∨ (q-w-(q-p)≤11*m ∧ q-w-4*(q-p)≤11*m) := by
  rcases a with ⟨_,_,_,_,_,_⟩
  omega

theorem budgets (a : Limits q m) (e : m=p+q+w-24) (h : 1≤m) (u : 1≤p) (v : 1≤w) :
    q≤22+m ∧ p-w≤12*m := by
  rcases a with ⟨_,_,_,_,_,_⟩
  omega
end E612.Ninth
