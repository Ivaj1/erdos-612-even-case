import BridgeKernel
namespace E612.Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {p' A B : Int}



theorem branch (hr : 16≤r) (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (hm : 27*r-9≤2*(R+z)) (hs : sector r R z) (hR : 1≤R)
    (hx : 1≤x) (hz : 1≤z) (hy : 1≤y)
    (tr : x+y+z=27*r-9+q) (b : R+q=x+w) (first : q*x+p*y≤2*r*p*q)
    (last : q*z+w*y≤2*r*q*w) (sz : z≤r) :
    crown r R z ≤ part (lend r x) 9 r x y z p q w := by
  unfold sector at hs
  have u := baseOuter hr hq hw hm hs.1 hR (by omega) last (by omega) sz
  have e := unmarked (T:=9) hr hp hq (by unfold lit;omega) first hx hy
  have p0 := nn (show 0≤lend r x by unfold lend;split <;> grind) e
  have cq := (stem r R z 13).1
  have cw := (stem r R z 13).2.1
  by_cases t : 2≤w
  · have := largeW hr t hz sz
    have := nn (Rat.le_of_lt (pos hq)) (sq (g r y q))
    unfold crown part;grind
  have ww : w=1 := by omega
  subst w
  by_cases a : 20≤q
  · have := largeQ hr a (y:=y) (by omega)
    have := sq (g r z 1)
    unfold crown part;grind
  exact core hr hp hq hs.1 hR hx hz (by omega) b first (by grind) sz (by omega)

def bank (r A B : Int) :=
  if 27*r-9≤2*(A+B) ∧ B≤r then max 0 (crown r A B) else rate r*stock r A B

theorem offer (hr : 16≤r) (hL : 1≤L) (hR : 1≤R)
    (hx : 1≤x) (hy : 1≤y) (hz : 1≤z) (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (tr : x+y+z=27*r-9+q) (l : L+q=z+p) (b : R+q=x+w)
    (first : q*x+p*y≤2*r*p*q) (last : q*z+w*y≤2*r*q*w)
    (hs : sector r R z) (out : ¬sector r x L) :
    bank r R z ≤ part (lend r x) 9 r x y z p q w := by
  have h := payment9 hr hL hR hx hy hz hp hq hw tr l b first last hs out
  have z0 := Rat.le_trans h (release hr hp hq first hx hy (by unfold sector at hs;omega))
  unfold bank
  split
  next t =>
    have := branch hr hp hq hw t.1 hs hR hx hz hy tr b first last t.2
    unfold stock at z0
    rw [ite_eq_right (by omega)] at z0
    simp only [Rat.max_def];grind
  exact z0

theorem wall : bank 32 405 23 = rate 32*(207595/12012) ∧
    (207595/12012:Rat)*2-33=9397/6006 := by decide +kernel

end E612.Bridge
