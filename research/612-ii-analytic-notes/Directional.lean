import Endpoint
/-!
A directional lower bound for an isolated endpoint.
All fees here are normalized as in Endpoint.lean.
-/
namespace E612.Endpoint
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

-- tau = (d/2 - R + 1)/r. In the first alternative of the
-- conclusion the previously proved reach bound already suffices.
theorem outerGeometry (e Z l tau : Rat)
    (he : 0≤e) (he1 : 16*e≤1) (hz : 0≤Z) (hz1 : Z≤11/12)
    (hl : l≤41/2-6*Z)
    (attains : l*e=tau+1/2-Z-11*e/2 ∨ l*e=tau-e-Z/2 ∨
      2*l*e=tau+27/2-11*e/2-2*Z) :
    tau≤17/10 := by
  have := nn (show 0≤41/2-6*Z-l by grind) he
  have := nn (show 0≤26-6*Z by grind) (show 0≤1-16*e by grind)
  have := nn (show 0≤43/2-6*Z by grind) (show 0≤1-16*e by grind)
  have := nn (show 0≤93/2-12*Z by grind) (show 0≤1-16*e by grind)
  grind

theorem smartCore (q Y h v Z e tau : Rat)
    (hq : 7≤q) (cq : q≤11 ∨ 12≤q) (he : 0≤e) (he1 : 16*e≤1)
    (hz : 0≤Z) (hz1 : Z≤11/12) (hy : Y=q*(1+h))
    (hv : v=Y-27/2+9*e/2) (ht : 0≤tau) (ht1 : tau≤17/10)
    (hw : tau≤v+Z) :
    -1/6≤3*q*h*h/2-2*tau*h := by
  by_cases s : h≤0
  · have := nn (show 0≤q by grind) (sq h)
    have := nn ht (show 0≤-h by grind)
    grind
  rcases cq with l|u
  · have := nn (show 0≤3*q*h-4*tau by grind) (show 0≤h by grind)
    grind
  have := nn (show 0≤q-12 by grind) (sq h)
  have := nn (show 0≤17/10-tau by grind) (show 0≤h by grind)
  have := sq (180*h-17)
  grind

theorem directional (p q w X Y Z g h B v e tau : Rat)
    (hp : 0≤p) (hq : 7≤q) (cw : 1≤w) (cq : q≤11 ∨ 12≤q)
    (he : 0≤e) (he1 : 16*e≤1) (hz : 0≤Z) (hz1 : Z≤11/12)
    (hy : Y=q*(1+h)) (hv : v=Y-27/2+9*e/2) (ht : 0≤tau)
    (ht1 : tau≤17/10) (hw : v+Z=tau+(w-1)*e)
    (hB : w*B=w-Z) (ha : 0≤X+v) (hg : h≤g) (hh : h≤1) :
    2*(1+e)*(11/12-Z)≤price p q w X g h B v e := by
  rw [← identity p q w X Z g h B v e (by grind)]
  have n := nn (show 0≤w-1 by grind) he
  have := smartCore q Y h v Z e tau hq cq he he1 hz hz1 hy hv ht ht1 (by grind)
  have := cross X v g h ha hg
  have := nn hp (sq g)
  have := nn n (show 0≤1-h by grind)
  have := congrArg (fun i => i*h) hw
  have := congrArg (fun i => i*e) hB
  grind

variable {r L x y z R p q w : Int}
/-- l is the exact reach. The new bound applies even when l≤15. -/
theorem directionalBound (a : Window r L x y z R p q w) (e X Y Z g h B v l : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1)
    (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (p:Rat)*g=p-X) (qh : Y=(q:Rat)*(1+h)) (wB : (w:Rat)*B=w-Z)
    (vd : v=Y-27/2+9*e/2)
    (l1 : l≤14*(r:Rat)-9-R-z) (l2 : 2*l≤27*(r:Rat)-9-2*R-z)
    (l3 : 2*l≤27*(r:Rat)-9-R-2*z)
    (att : l=14*(r:Rat)-9-R-z ∨ 2*l=27*(r:Rat)-9-2*R-z ∨ 2*l=27*(r:Rat)-9-R-2*z) :
    2*(1+e)*(11/12-Z)≤price p q w X g h B v e := by
  have old := bound a e X Y Z g h B v l he hr xe ye ze pg qh wB vd l1 l2 l3
  by_cases s : 11/12≤Z
  · have := nn (show 0≤1+e by grind) (show 0≤Z-11/12 by grind)
    grind
  by_cases t : 41/2-6*Z≤l
  · have := nn (show 0≤1+e by grind) (show 0≤l-41/2+6*Z by grind)
    grind
  let tau := 27/2-7*e/2-(R:Rat)*e
  have e0 : 0≤e := by grind
  have e1 : 16*e≤1 := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a.hr) e0
    grind
  have z0 : 0≤Z := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a.hz) e0
    grind
  have tau0 : 0≤tau := by
    have j := a.mark.2.1
    have k := a.hz
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (show 2*R≤27*r-9 by omega)) e0
    unfold tau
    grind
  have tau1 : tau≤17/10 := by
    apply outerGeometry e Z l tau e0 e1 z0 (by grind) (by grind)
    unfold tau
    rcases att with j|j|j <;> have := congrArg (fun i => i*e) j <;> grind
  have eq : v+Z=tau+((w:Rat)-1)*e := by
    have := a.triple
    have := a.right
    have k : y+z+R=27*r-9+w := by omega
    have := congrArg (fun i : Int => (i:Rat)*e) k
    unfold tau
    grind
  obtain ⟨k1,k2,_,_⟩ := caps a
  have p1 := Rat.intCast_le_intCast.mpr a.hp
  have w1 := Rat.intCast_le_intCast.mpr a.hw
  have q7 := Rat.intCast_le_intCast.mpr k1
  apply directional p q w X Y Z g h B v e tau (by grind) (by grind) (by grind) _
    e0 e1 z0 (by grind) qh vd tau0 tau1 eq wB
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (geometry a).2.2.1) e0
    grind
  · have := Rat.intCast_le_intCast.mpr a.first
    exact scaledPair r x y p q e X Y g h (by grind) (by grind) e0 hr xe ye pg qh (by grind)
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr k2) e0
    have := congrArg (fun i => (q:Rat)*i) hr
    exact Rat.le_of_mul_le_mul_left (c:=(q:Rat)) (by grind) (by grind)
  · by_cases u : q≤11
    · have := Rat.intCast_le_intCast.mpr u
      grind
    have := Rat.intCast_le_intCast.mpr (show 12≤q by omega)
    grind
end E612.Endpoint

