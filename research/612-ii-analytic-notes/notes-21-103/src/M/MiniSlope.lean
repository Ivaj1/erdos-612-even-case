import MiniPrice
namespace E612.Mini
open Endpoint
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {p q w X Y Z g h B v e J a b K D C A U F P : Rat}

theorem quad (q : Rat) (ca : 0<A) (d : F*F≤4*A*B*U) :
    0≤A*q*q+F*q+B*U := by
  have := sq (2*A*q+F)
  apply Rat.le_of_mul_le_mul_left (c:=A) _ ca
  grind

theorem envelope (pe : 0<e) (hq : 4≤q) (alt : 15≤P+q)
    (yh : Y=q*(1+h)) (link : Y-15/2+5*e/2≤P*e)
    (b0 : 0≤B) (c4 : B≤4*C) (ce : C*e≤3)
    (u : U=15/2+25*e/2) (a0 : A=6+C*e)
    (f : F=D-C*U-B*(1+e)) (disc : F*F≤4*A*B*U) :
    0≤3*P+9*q-C*Y+B*h+D-45 := by
  have := nn (show 0≤C by grind) (show 0≤e by grind)
  have qa := quad q (show 0<A by grind) disc
  have k := congrArg (fun t => t*q*q) a0
  have l := congrArg (fun t => t*q) f
  have m := congrArg (fun t => B*t) yh
  have xx : (0≤3*P+3*q-45-C*(Y-U+e*q) ∧ 0≤Y-U+e*q) ∨ Y≤U-e*q := by
    by_cases d : Y≤U-e*q
    · exact Or.inr d
    have := nn (show 0≤3-C*e by grind) (show 0≤Y-U+e*q by grind)
    have z := congrArg (fun t => 3*t) u
    left; refine ⟨?_,by grind⟩
    apply Rat.le_of_mul_le_mul_left (c:=e) _ pe
    grind
  apply Rat.le_of_mul_le_mul_left (c:=q) _ (show 0<q by grind)
  rcases xx with ⟨t,r⟩|t
  · have := nn (show 0≤q by grind) t
    have := nn b0 r
    grind
  have := nn (show 0≤q by grind) (show 0≤P+q-15 by grind)
  have := nn (show 0≤C by grind) (show 0≤q-4 by grind)
  have := nn (show 0≤C*q-B by grind) (show 0≤U-e*q-Y by grind)
  grind

theorem mix (w0 : 1≤w) (h0 : -1≤h) (h2 : h≤1) (e0 : 0≤e) (ee : 4*e≤1)
    (z0 : 0≤Z) (z1 : Z≤w*(1-h))
    (reg : (a=1 ∧ b=4 ∧ F=1) ∨ (a=3/2 ∧ b=3 ∧ F=(2+e)*(2+e))) :
    0≤(w-1)*((12+4*a*e)*(1+e)-3)+
      (4*(1+e)*(b-a)-9-12*e-9*h)*Z+F := by
  have e1 := nn (show 0≤w-1 by grind) e0
  have e2 := nn (show 0≤w-1 by grind) (sq e)
  have e3 := nn (show 0≤w by grind) (sq (h-2/3))
  have e4 := nn (show 0≤w by grind) (sq (h-(1-e)/3))
  by_cases c : 0≤4*(1+e)*(b-a)-9-12*e-9*h
  · have := nn c z0
    have := sq e
    rcases reg with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> grind
  have := nn (show 0≤ -(4*(1+e)*(b-a)-9-12*e-9*h) by grind)
    (show 0≤w*(1-h)-Z by grind)
  rcases reg with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> grind

theorem toll (e0 : 0<e) (ee : 4*e≤1) (hq : 4≤q) (w0 : 1≤w)
    (h0 : -1≤h) (h2 : h≤1) (yh : Y=q*(1+h))
    (z0 : 0≤Z) (z1 : Z≤w*(1-h)) (sum : 16≤p+q+w)
    (vp : Y-15/2+5*e/2≤p*e)
    (est : p+q-15-(q-5)*e+(15-2*q-(q+5)*e)*h+4*w*(1+e)-(3+3*h+4*e)*Z≤2*J)
    (reg : (a=1 ∧ b=4 ∧ F=1) ∨ (a=3/2 ∧ b=3 ∧ F=(2+e)*(2+e)))
    (c : C=6+3*e+4*(1+e)*a) (d : D=4*(1+e)*(3+a*(15-4*e)-K*e)+15*e-F)
    (u : U=15/2+25*e/2) (bb : B=45-15*e) (bc : B≤4*C) (ce : C*e≤3)
    (disc : (D-C*U-B*(1+e))*(D-C*U-B*(1+e))≤4*(6+C*e)*B*U) :
    2*(1+e)/3*(K*e-a*(15-5*e+w*e-Y-Z)-b*Z)≤J := by
  have v := mix w0 h0 h2 (Rat.le_of_lt e0) ee z0 z1 reg
  have := nn (show 0≤w-1 by grind) (Rat.le_of_lt e0)
  have g := envelope (P:=p+w-1) e0 hq (by grind) yh (by grind) (by grind) bc ce u rfl rfl disc
  have := congrArg (fun t => t*Y) c
  have := congrArg (fun t => t*h) bb
  have := congrArg (fun t => 3*e*t) yh
  grind
end E612.Mini
