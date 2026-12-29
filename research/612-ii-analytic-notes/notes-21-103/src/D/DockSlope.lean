import DockPrice
namespace E612.Dock
open Endpoint
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e J a b K D C A U F P : Rat}

theorem quad (q : Rat) (ca : 0<A) (d : F*F≤4*A*B*U) :
    0≤A*q*q+F*q+B*U := by
  have := sq (2*A*q+F)
  apply Rat.le_of_mul_le_mul_left (c:=A) _ ca
  grind

theorem envelope (pe : 0<e) (hq : 5≤q) (alt : 18≤P+q)
    (yh : Y=q*(1+h)) (link : Y-9+3*e≤P*e)
    (b0 : 0≤B) (c4 : B≤5*C) (ce : C*e≤1)
    (u : U=9+15*e) (a0 : A=2+C*e)
    (f : F=18+D-C*U-B*e) (disc : F*F≤4*A*B*U) :
    0≤P+3*q-C*Y+B*(1+h)+D := by
  have := nn (show 0≤C by grind) (show 0≤e by grind)
  have qa := quad q (show 0<A by grind) disc
  have k := congrArg (fun t => t*q*q) a0
  have l := congrArg (fun t => t*q) f
  have m := congrArg (fun t => B*t) yh
  have xx : (0≤P+q-18-C*(Y-U+e*q) ∧ 0≤Y-U+e*q) ∨ Y≤U-e*q := by
    by_cases d : Y≤U-e*q
    · exact Or.inr d
    have := nn (show 0≤1-C*e by grind) (show 0≤Y-U+e*q by grind)
    have z := congrArg (fun t => 1*t) u
    left; refine ⟨?_,by grind⟩
    apply Rat.le_of_mul_le_mul_left (c:=e) _ pe
    grind
  apply Rat.le_of_mul_le_mul_left (c:=q) _ (show 0<q by grind)
  rcases xx with ⟨t,r⟩|t
  · have := nn (show 0≤q by grind) t
    have := nn b0 r
    grind
  have := nn (show 0≤q by grind) (show 0≤P+q-18 by grind)
  have := nn (show 0≤C by grind) (show 0≤q-5 by grind)
  have := nn (show 0≤C*q-B by grind) (show 0≤U-e*q-Y by grind)
  grind


def ok (a K e l m : Rat) : Prop :=
  let C := 2+e+4*(1+e)*a
  let D := -32+16*e-4*(1+e)*(e*K-a*(18-5*e))+l+m
  let B := 18-6*e-m
  let U := 9+15*e
  0≤B ∧ B≤5*C ∧ C*e≤1 ∧ (18+D-C*U-B*e)*(18+D-C*U-B*e)≤4*(2+C*e)*B*U

theorem toll (pe : 0<e) (hq : 5≤q) (w0 : 1≤w) (yh : Y=q*(1+h))
    (sum : 19≤p+q+w) (vp : Y-9+3*e≤p*e)
    (est : p+q-18-(q-6)*e+(18-2*q-(q+6)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J)
    (l m : Rat) (reg : ok a K e l m)
    (mix : l-m*h≤(w-1)*((4+4*a*e)*(1+e)-1)+(4*(1+e)*(b-a)-3-4*e-3*h)*Z) :
    2*(1+e)*(K*e-a*(18-6*e+w*e-Y-Z)-b*Z)≤J := by
  let C := 2+e+4*(1+e)*a
  let D := -32+16*e-4*(1+e)*(e*K-a*(18-5*e))+l+m
  let B := 18-6*e-m
  let U := 9+15*e
  obtain ⟨bc,bc',ce,disc⟩ := reg
  have := nn (show 0≤w-1 by grind) (Rat.le_of_lt pe)
  have g := envelope (P:=p+w-1) (B:=B) (C:=C) (U:=U) (D:=D)
    pe hq (by grind) yh (by grind) bc bc' ce rfl rfl rfl disc
  unfold B C D at g
  have := congrArg (fun t => e*t) yh
  grind

theorem mix (pe : 0<e) (hq : 5≤q) (w0 : 1≤w) (yh : Y=q*(1+h))
    (sum : 19≤p+q+w) (vp : Y-9+3*e≤p*e)
    (est : p+q-18-(q-6)*e+(18-2*q-(q+6)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J)
    (a0 : 0≤a) (dc : C=4*(1+e)*(b-a)-3-4*e) (c0 : 0≤C)
    (z0 : 0≤Z) (z1 : Z≤w*(1-h)) (hi : h≤1)
    (v0 : ok a K e 0 0) (v1 : ok a K e (C-27/100) (6/5+C)) :
    2*(1+e)*(K*e-a*(18-6*e+w*e-Y-Z)-b*Z)≤J := by
  have := nn (show 0≤w-1 by grind) (Rat.le_of_lt pe)
  have := nn (show 0≤w-1 by grind) (nn (nn a0 (Rat.le_of_lt pe)) (show 0≤1+e by grind))
  have := congrArg (fun t => t*Z) dc
  by_cases h0 : 0≤C-3*h
  · refine toll pe hq w0 yh sum vp est _ _ v0 ?_
    have := nn h0 z0
    grind
  refine toll pe hq w0 yh sum vp est _ _ v1 ?_
  have := nn (show 0≤3*h-C by grind) (show 0≤w*(1-h)-Z by grind)
  have := nn (show 0≤w-1 by grind) (nn c0 (show 0≤1-h by grind))
  have := nn (show 0≤w-1 by grind) (sq (h-1/2))
  have := sq (h-3/10)
  grind
end E612.Dock
