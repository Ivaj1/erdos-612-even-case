import GulfSmall
import GulfWide
import GulfMid
import PairPeriod
import PairScore
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

theorem gap (hr : 16≤r) (exc : r≤21 ∨ r=31 ∨ r=32) (ht : 103≤t) : Counter r t := by
  by_cases a : r≤21
  · obtain ⟨P,p,w,b,H,C,e,F,s⟩ := choose hr ht (n:=2) (by omega) (by omega) (by omega)
    by_cases h : r=16
    · subst r; exact r16 s
    by_cases h : r=17
    · subst r; exact r17 s
    by_cases h : r=18
    · subst r; exact r18 s
    by_cases h : r=19
    · subst r; exact r19 s
    by_cases h : r=20
    · subst r; exact r20 s
    by_cases h : r=21
    · subst r; exact r21 s
    omega
  obtain ⟨P,p,w,b,H,C,e,F,s⟩ := choose hr ht (n:=3) (by omega) (by omega) (by omega)
  rcases (show r=31 ∨ r=32 by omega) with h|h
  · subst r; exact r31 s
  subst r; exact r32 s

theorem allLarge (hr : 3≤r) (ht : 103≤t) : Counter r t := by
  by_cases a : r=3
  · subst r
    obtain ⟨P,H,A,B,p,q,u,v,z,w,s⟩ := Pairing.explicit (t:=t) (by omega)
    exact Pairing.period s (Pairing.deficit s (.inl (by omega)))
  by_cases g : r≤15
  · exact small (by omega) g ht
  by_cases l : r≤21 ∨ r=31 ∨ r=32
  · exact gap (by omega) l ht
  exact long (by omega) (by omega) ht
end E612.Gulf
