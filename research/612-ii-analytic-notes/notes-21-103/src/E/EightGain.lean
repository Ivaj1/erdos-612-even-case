import EightIncome
import EightAngles
namespace E612.Eight
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

def Near (p q w : Int) (x b : Rat) :=
  (q:Rat)*x≤(p:Rat)*(x+b+2*q-24)+1/10 ∧ (q:Rat)*b≤(w:Rat)*(x+b+2*q-24)+1/10

theorem flat (g : tilts A B a d) (hm : 1≤m)
    (xl : q-w-(q-p)≤11*m) (xh : q-w-4*(q-p)≤11*m) :
    a*((q:Rat)-w)-d*((q:Rat)-p)≤(m:Rat) := by
  obtain ⟨i,j,k,l,_⟩ := limits g
  have := Rat.intCast_le_intCast.mpr xl
  have := Rat.intCast_le_intCast.mpr xh
  have := nn (show 0≤1-11*a by grind) (Rat.intCast_nonneg.mpr (show 0≤m by omega))
  by_cases b : p≤q
  · have := nn (show 0≤d-a by grind) (show 0≤(q:Rat)-p by have := Rat.intCast_le_intCast.mpr b;grind)
    have := nn i (show 0≤11*(m:Rat)-((q:Rat)-w-((q:Rat)-p)) by grind)
    grind
  have := nn (show 0≤4*a-d by grind) (show 0≤(p:Rat)-q by
    have := Rat.intCast_le_intCast.mpr (show q≤p by omega);grind)
  have := nn i (show 0≤11*(m:Rat)-((q:Rat)-w-4*((q:Rat)-p)) by grind)
  grind

theorem climb (g : tilts A B a d) (ha : 0≤A) (hb : 0≤B) (s : A+B≤12)
    (t : Limits q m) (e : m=p+q+w-24) (hm : 1≤m) (hp : 1≤p) (hw : 1≤w)
    (f : Near p q w A B ∨ (q-w-(q-p)≤11*m ∧ q-w-4*(q-p)≤11*m)) :
    a*((q:Rat)-w)-d*((q:Rat)-p)≤(m:Rat) := by
  rcases f with f|⟨l,h⟩
  · unfold Near at f
    rcases special t e hm hp hw with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨l,h⟩
    · subst m;have := oneLeft g ha hb s (by grind) (by grind);grind
    · subst m;have := oneNext g ha hb s (by grind) (by grind);grind
    · subst m;have := twoLeft g ha hb s (by grind) (by grind);grind
    · subst m;have := twoNext g ha hb s (by grind) (by grind);grind
    exact flat g hm l h
  exact flat g hm l h

theorem ramp (hr : 3000≤r) (s : Limits q m) (e : m=p+q+w-24)
    (hm : 1≤m) (hp : 1≤p) (hw : 1≤w) :
    r*(p-w)≤16*cost r p q w := by
  obtain ⟨a,b⟩ := budgets s e hm hp hw
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤12*m-(p-w) by omega)
  have := Int.mul_nonneg (show 0≤r-3000 by omega) (show 0≤m-1 by omega)
  unfold cost;subst m;grind

theorem fromSlope {δ g : Rat} (hr : 3000≤r) (h : 0≤δ)
    (f : g≤((p:Rat)+q+w-24)*δ) :
    ((p:Rat)+w-2*q)*δ/3+((r:Rat)-1/3)*g≤(cost r p q w:Rat)*δ := by
  have u := Rat.intCast_le_intCast.mpr hr
  have := Rat.mul_le_mul_of_nonneg_left f (show 0≤(r:Rat)-1/3 by grind)
  unfold cost;grind
end E612.Eight
