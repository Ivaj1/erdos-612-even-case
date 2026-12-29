import GulfSeal
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

set_option maxRecDepth 5200
theorem r16 (s : Data 16 t 2 P p w b H C e F) : Counter 16 t := by
  have := s.range;have := s.sides;have := s.link;have := s.rem;have := s.cut
  apply finish s (K:=10) (j:=C/4) (by decide) (by decide)
  all_goals simp +arith only at *
  all_goals first | omega | by_cases g : F≤6 <;> first | omega | (
    have v : 2*P-3*t≤4 ∨ 2*P-3*t=5 ∨ 6≤2*P-3*t := by omega
    rcases v with v|v|v <;> first | omega | (
      have z : H=1 ∨ H=2 ∨ 3≤H := by omega
      rcases z with z|z|z <;> omega))

theorem r17 (s : Data 17 t 2 P p w b H C e F) : Counter 17 t := by
  have := s.range;have := s.sides;have := s.link;have := s.rem;have := s.cut
  apply finish s (K:=11) (j:=C/4) (by decide) (by decide)
  all_goals simp +arith only at *
  all_goals omega

theorem r18 (s : Data 18 t 2 P p w b H C e F) : Counter 18 t := by
  have := s.range;have := s.sides;have := s.link;have := s.rem;have := s.cut
  apply finish s (K:=11) (j:=C/4) (by decide) (by decide)
  all_goals simp +arith only at *
  all_goals omega

theorem r19 (s : Data 19 t 2 P p w b H C e F) : Counter 19 t := by
  have := s.range;have := s.sides;have := s.link;have := s.rem;have := s.cut
  apply finish s (K:=11) (j:=C/4) (by decide) (by decide)
  all_goals simp +arith only at *
  all_goals omega

theorem r20 (s : Data 20 t 2 P p w b H C e F) : Counter 20 t := by
  have := s.range;have := s.sides;have := s.link;have := s.rem;have := s.cut
  apply finish s (K:=12) (j:=C/4) (by decide) (by decide)
  all_goals simp +arith only at *
  all_goals omega

theorem r21 (s : Data 21 t 2 P p w b H C e F) : Counter 21 t := by
  have := s.range;have := s.sides;have := s.link;have := s.rem;have := s.cut
  apply finish s (K:=12) (j:=C/4) (by decide) (by decide)
  all_goals simp +arith only at *
  all_goals omega

theorem r31 (s : Data 31 t 3 P p w b H C e F) : Counter 31 t := by
  have := s.range;have := s.sides;have := s.link;have := s.rem;have := s.cut
  apply finish s (K:=18) (j:=C/6) (by decide) (by decide)
  all_goals simp +arith only at *
  all_goals omega

theorem r32 (s : Data 32 t 3 P p w b H C e F) : Counter 32 t := by
  have := s.range;have := s.sides;have := s.link;have := s.rem;have := s.cut
  apply finish s (K:=18) (j:=C/6) (by decide) (by decide)
  all_goals simp +arith only at *
  all_goals omega

end E612.Gulf
