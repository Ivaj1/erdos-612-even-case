import GulfSeal
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

theorem round (s : Data r t n P p w b H C e F) (hr : r≤14*n ∨ r≤43) :
    (11≤F → 3*t+2≤2*P) ∧ (F=14 → 3*t+4≤2*P) ∧
    (12≤F → 12*n≤r) := by
  have := s.range;have := s.cut;have := s.rem;have := s.link;have := limits s
  have h : ∀ l, l≤F → 4*n*l≤2*r+e-H := by
    intro l hl
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hl (by omega)) s.cut.1
  refine ⟨?_,?_,?_⟩
  · intro l
    have := h 11 l
    have := Int.lt_of_mul_lt_mul_left
      (show (2*r-1)*1<(2*r-1)*(2*P-3*t) by omega)
      (show 0≤2*r-1 by omega)
    omega
  · intro l
    have := h 14 (by omega)
    have := Int.lt_of_mul_lt_mul_left
      (show (2*r-1)*3<(2*r-1)*(2*P-3*t) by omega)
      (show 0≤2*r-1 by omega)
    omega
  intro l
  have := h 12 l
  omega

theorem sides (s : Data r t n P p w b H C e F) (hr : r≤14*n ∨ r≤43) :
    H+2*n*P+C≤6*n*p ∧ 2*H+2*n*P+C-2*n*(p-b)≤2*(6*n)*w := by
  have := s.range;have := s.sides;have := s.link;have := limits s
  obtain ⟨f,g,_⟩ := round s hr
  have u : 14-F≤3*p-P := by
    by_cases h : 11≤F
    · have := f h
      by_cases k : F=14
      · have := g k;omega
      omega
    omega
  have := Int.mul_nonneg (show 0≤2*n by omega) (show 0≤3*p-P-(14-F) by omega)
  have := Int.mul_nonneg (show 0≤2*n by omega) (show 0≤6*w+p-b-3*p by omega)
  grind

theorem pay (s : Data r t n P p w b H C e F) (hr : r≤14*n ∨ r≤43)
    (lo : 11*n≤r) :
    0≤n*(-4*P+18*b-2*p-32)+(e+C+2*H)+2*(r-11*n)*(b-3) := by
  have := s.range;have := s.sides;have := s.link;have := limits s;have := s.rem
  obtain ⟨f,_,g⟩ := round s hr
  have h : 0≤b-3 := by omega
  have := Int.mul_nonneg (show 0≤r-11*n by omega) h
  by_cases a : 12≤F
  · have := Int.mul_nonneg (show 0≤r-12*n by have := g a;omega) h
    have := Int.mul_nonneg (show 0≤n by omega) (show 0≤ -4*P+18*b-2*p-32+9+2*(b-3) by omega)
    grind
  by_cases o : 11≤F
  · have := f o
    have := Int.mul_nonneg (show 0≤n by omega) (show 0≤ -4*P+18*b-2*p-32+20 by omega)
    have v := s.cut.1
    rw [show F=11 by omega] at v
    grind
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤ -4*P+18*b-2*p-32+9 by omega)
  grind
end E612.Gulf
