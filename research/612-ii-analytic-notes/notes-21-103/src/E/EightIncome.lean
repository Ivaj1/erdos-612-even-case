import EightDir
namespace E612.Eight
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

def Paid (q m : Int) (c d : Rat) :=
  c*((q:Rat)-1)+d*(23+(m:Rat)-2*q)≤(m:Rat)
structure Rates (c d : Rat) : Prop where
  dir : 0≤c+d
  monotone : c≤2*d
  high : d≤1
  u1 : Paid 11 1 c d
  u2 : Paid 10 2 c d
  u4 : Paid 9 4 c d
  u9 : Paid 8 9 c d
  u26 : Paid 7 26 c d

theorem incline {q0 m0 : Int} (a : Rates c d) (u : q0≤q) (v : m0≤m) (b : Paid q0 m0 c d) :
    Paid q m c d := by
  have f := nn (show 0≤2*d-c by have := a.monotone;grind)
    (show 0≤(q:Rat)-q0 by have := Rat.intCast_le_intCast.mpr u;grind)
  have g := nn (show 0≤1-d by have := a.high;grind)
    (show 0≤(m:Rat)-m0 by have := Rat.intCast_le_intCast.mpr v;grind)
  unfold Paid at *
  grind

theorem payRate (t : Limits q m) (e : m=p+q+w-24) (hm : 1≤m) (hw : 1≤w) (a : Rates c d) :
    c*((q:Rat)-w)-d*((q:Rat)-p)≤(m:Rat) := by
  have z : Paid q m c d := by
    by_cases b : 11≤q
    · exact incline a b hm a.u1
    rcases t with ⟨_,_,_,_,_,_⟩
    by_cases s : 10≤q
    · exact incline a s (by omega) a.u2
    by_cases g : 9≤q
    · exact incline a g (by omega) a.u4
    by_cases h : 8≤q
    · exact incline a h (by omega) a.u9
    exact incline a (by omega) (by omega) a.u26
  have x := nn a.dir (show 0≤(w:Rat)-1 by have := Rat.intCast_le_intCast.mpr hw;grind)
  subst m
  unfold Paid at z
  grind

theorem neutralRate (hg : 0≤d) (a : 4*c≤d) (e : 0≤v) (f : j≤4*v) (u : 0≤j) :
    c*j-d*v≤0 := by
  by_cases o : c≤0
  · have := nn (show 0≤-c by grind) u;have := nn hg e;grind
  have := nn (show 0≤c by grind) (show 0≤4*v-j by grind)
  have := nn (show 0≤d-4*c by grind) e
  grind

theorem facet (s : c<d) (g : a≤j)
    (low : k-d*a<h-c*a) : k<h+(d-c)*j := by
  have := nn (show 0≤d-c by grind) (show 0≤j-a by grind)
  grind

theorem loading {α β K : Rat} (lo : 0≤k)
    (h : K+c*α≤d*β) (w : A=a-α*k) (y : B=b+β*k) :
    (v-d*B-c*A)-(v-d*b-c*a)≤-K*k := by
  have := nn (show 0≤d*β-(K+c*α) by grind) lo
  rw [w,y];grind
end E612.Eight
