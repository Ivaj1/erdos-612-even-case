import GulfBudget
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

theorem wide (s : Data r t n P p w b H C e F) (hr : r≤14*n ∨ r≤43)
    (lo : 11*n≤r) : Counter r t := by
  have := s.range;have := s.sides;have := s.link;have := limits s;have := s.rem
  have := pay s hr lo
  have := sides s hr
  by_cases a : n=2
  · have c : 2*n*(-3)≤C := by omega
    apply finish s (K:=6*n) (by omega) (by omega) (by omega) c (by assumption)
    subst n
    grind
  have c : 2*n*(-2)≤C := by omega
  apply finish s (K:=6*n) (by omega) (by omega) (by omega) c (by assumption)
  grind

theorem long (hr : 22≤r) (exc : r≤30 ∨ 33≤r) (ht : 103≤t) : Counter r t := by
  let n := r/11
  have l : 11*n≤r ∧ r≤11*n+10 := by unfold n;omega
  obtain ⟨P,p,w,b,H,C,e,F,s⟩ :=
    choose (r:=r) (n:=n) (by omega) ht (by omega) (by omega) (by omega)
  exact wide s (by omega) l.1
end E612.Gulf
