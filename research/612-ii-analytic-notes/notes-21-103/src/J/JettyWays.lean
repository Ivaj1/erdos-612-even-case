import JettyReach
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

variable {H X Y h k' l : Int}

theorem single (hr : 16≤r) (e : 5≤H)
    (x : X≤H+2 ∨ 54≤H ∧ X≤H+4)
    (y : Y≤H-5 ∨ 6≤H ∧ Y≤H-4 ∨ 54≤H ∧ Y≤H+1) :
    route r H X Y := by
  intro A B C D a b p q
  obtain ⟨l,g,u⟩:=a;obtain ⟨t,v,f⟩:=b
  have z : pivot r (H+9) A B C D := by
    apply (Shore.criterion hr (by omega) (by omega) l (by omega) t u f).mpr
    unfold sector at u f
    exact ⟨left hr (by omega) (by omega) t (by omega) (by omega),
      right hr (by omega) (by omega) t (by omega) v (by omega)⟩
  have road0:=Road.move (P:=upper) g z (.stop v)
  rw [show B+(H+9)-D+(H+9)+(C+(H+9)-A)-27+0=3*H+(C-D)-(A-B) by omega] at road0
  exact ⟨_,road0⟩

theorem budgets (hr : 16≤r) (a : 0≤h) (b : 0≤k') (c : 0≤l)
    (d : 1≤h+k'+l) (f : 5*h+6*k'+54*l≤H) :
    route r H (H+2*h+2*k'+4*l) (H-5*h-4*k'+l) := by
  suffices ∀ n : Nat, ∀ h k l H : Int, h+k+l≤n → 0≤h → 0≤k → 0≤l → 1≤h+k+l →
     5*h+6*k+54*l≤H → route r H (H+2*h+2*k+4*l) (H-5*h-4*k+l) from
    this (h+k'+l).toNat h k' l H (by omega) a b c d f
  intro n
  induction n with
  | zero => intro h k l H u a b c d f;omega
  | succ n ih =>
    intro h k l H u a b c d f
    by_cases t : h+k+l=1
    · exact single hr (by omega) (by omega) (by omega)
    by_cases z : 1≤h
    · have r0:=ih (h-1) k l (H-5) (by omega) (by omega) b c (by omega) (by omega)
      have m:=append (single hr (H:=5) (X:=7) (Y:=0) (by omega) (by omega) (by omega)) r0
        (by omega) (by omega) (by omega) (by omega)
      rw [show 5+(H-5)=H by omega,show 7+(H-5+2*(h-1)+2*k+4*l)=H+2*h+2*k+4*l by omega,
        show 0+(H-5-5*(h-1)-4*k+l)=H-5*h-4*k+l by omega] at m
      exact m
    by_cases y : 1≤k
    · have r0:=ih h (k-1) l (H-6) (by omega) a (by omega) c (by omega) (by omega)
      have m:=append (single hr (H:=6) (X:=8) (Y:=2) (by omega) (by omega) (by omega)) r0
        (by omega) (by omega) (by omega) (by omega)
      rw [show 6+(H-6)=H by omega,show 8+(H-6+2*h+2*(k-1)+4*l)=H+2*h+2*k+4*l by omega,
        show 2+(H-6-5*h-4*(k-1)+l)=H-5*h-4*k+l by omega] at m
      exact m
    have r0:=ih h k (l-1) (H-54) (by omega) a b (by omega) (by omega) (by omega)
    have m:=append (single hr (H:=54) (X:=58) (Y:=55) (by omega) (by omega) (by omega)) r0
      (by omega) (by omega) (by omega) (by omega)
    rw [show 54+(H-54)=H by omega,show 58+(H-54+2*h+2*k+4*(l-1))=H+2*h+2*k+4*l by omega,
        show 55+(H-54-5*h-4*k+(l-1))=H-5*h-4*k+l by omega] at m
    exact m
end E612.Jetty
