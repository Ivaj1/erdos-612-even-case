import PiersNormal
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

open Endpoint
variable {f : Price}

theorem points (a : Window r L x y z R p q w) (b : rare r x y z p q w) :
    rate r*(reserve r R z:Rat)≤single r x y z p q w := by
  have := a.right
  rw [show R=x+w-q by omega]
  rcases b with ⟨rfl,rfl,rfl,j⟩
  rcases j with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  all_goals decide +kernel

theorem spare (a : Window r L x y z R p q w) :
    rate r*(reserve r R z:Rat)≤single r x y z p q w := by
  by_cases d : fine r p q w y z<0
  · exact points a (pin a d)
  let e := eps r
  let v := X r y-9+3*e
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
  have z0 := a.right
  have h0 := a.triple
  by_cases l : 0≤edgeLine r R z
  · rw [show reserve r R z=edgeLine r R z by unfold reserve;omega]
    have b := convert (p:=p) (w:=w) (y:=y) (z:=z) (R:=R) (Z:=X r z) (h:=-g r y q)
       a.hr a.hq hr j' rfl (by omega) (by omega)
    have v := k.2;grind
  rw [show reserve r R z=0 by unfold reserve;omega]
  have := k.1;grind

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

theorem double (hr0 : 3≤r ∧ r≤5) (a : Step r L x y z R p q w) (j : f x L-f R z≤264*(cost r p q w:Rat)) :
    V f r x L-V f r R z≤U r x p+U r y q+U r z w := by
  have := Rat.mul_le_mul_of_nonneg_left j
    (scaling hr0).2.2
  have h := congrArg (fun i : Int => (i:Rat)*eps r) a.triple
  have b := (scaling hr0).2.1
  have := congrArg (fun t => t*eps r) h
  have := congrArg (fun t => t*((p:Rat)+q+w-18)) b
  have := congrArg (fun t => t*((p:Rat)+q+w-18)*eps r) b
  unfold V U X
  unfold cost rate at *
  grind
end E612.Piers
