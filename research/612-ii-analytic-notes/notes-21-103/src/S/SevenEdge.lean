import SevenShape
namespace E612.Seven
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

open Endpoint
variable {f : Price}
theorem spare (a : Window r L x y z R p q w) :
    rate r*(reserve r R z:Rat)≤single r x y z p q w := by
  let e := eps r
  let v := X r y-21/2+7*e/2
  obtain ⟨he,hr,_⟩ := scaling a.hr
  have i := gap r x a.hp
  have j := gap r y a.hq
  have u := gap r z a.hw
  have j' : X r y=(q:Rat)*(1+ -g r y q) := by grind
  have k := normalized a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl
  have eq : single r x y z p q w=Endpoint.price p q w (X r x) (g r x p)
      (-g r y q) (g r z w) v e := by
    rw [← identity p q w (X r x) (X r z) (g r x p) (-g r y q)
      (g r z w) v e (by grind)]
    unfold single edge half U v e
    grind
  rw [eq]
  have st := a.stop; unfold lit at st
  have lf := a.left;have rg := a.right;have ht := a.triple;have hw := a.hw
  have b : 21*r-32-2*(R+z)≤2*(p-13) := by omega
  let t := max 0 (21*r-32-2*(R+z))
  have br : reserve r R z≤23562000*(r-4)*t := by
    have := a.hr
    have := Int.mul_le_mul_of_nonneg_left
      (show bank r R z≤23562000*t by unfold bank t;omega) (show 0≤r-4 by omega)
    unfold reserve;grind
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
     (Rat.intCast_le_intCast.mpr br) (scaling a.hr).2.2)
  have formula : rate r*((23562000*(r-4)*t:Int):Rat)=(1-3*e-4*e*e)*(t:Rat)/10 := by
    have := congrArg (fun i => i*(t:Rat)) hr
    have := congrArg (fun i => i*(t:Rat)*eps r) hr
    unfold rate e;grind
  rw [formula]
  have p0 := Rat.intCast_nonneg.mpr (show 0≤t by unfold t;omega)
  have := nn (Rat.le_of_lt he) p0
  have := nn (sq e) p0
  by_cases d : t=0
  · rw [d];grind
  have := Rat.intCast_le_intCast.mpr (show t≤2*(p-13) by unfold t at *;omega)
  grind

theorem enter (b : limit r f) (a : Window r L x y z R p q w) :
    -(V f r R z)≤single r x y z p q w := by
  have t := (b R z a.hR a.hz a.mark).1
  have := Rat.mul_le_mul_of_nonneg_left t (scaling a.hr).2.2
  have := spare a
  unfold V; grind

theorem leave (b : limit r f) (a : Window r R z y x L w q p) :
    V f r x L≤single r z y x w q p := by
  have h : lit r x L := by have := a.mark; unfold lit at *; omega
  have t := (b x L a.hz a.hR h).2
  have := Rat.mul_le_mul_of_nonneg_left t (scaling a.hr).2.2
  have := spare a
  unfold V; grind

theorem double (a : Step r L x y z R p q w) (j : f x L-f R z≤471240000*(cost r p q w:Rat)) :
    V f r x L-V f r R z≤U r x p+U r y q+U r z w := by
  have := Rat.mul_le_mul_of_nonneg_left j
    (scaling a.hr).2.2
  have h := congrArg (fun i : Int => (i:Rat)*eps r) a.triple
  have b := (scaling a.hr).2.1
  have := congrArg (fun t => t*eps r) h
  have := congrArg (fun t => t*((p:Rat)+q+w-21)) b
  have := congrArg (fun t => t*((p:Rat)+q+w-21)*eps r) b
  unfold V U X
  unfold cost rate at *
  grind
end E612.Seven
