import BeamCalc
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def pledge (r z : Int) : Rat := max 0 ((r:Rat)-3-z/2)

theorem triple (hr : 16≤r) (tr : x+y+z=27*r-9+q) :
    U r x p+U r y q+U r z w = rate r*(cost 9 r p q w:Rat) := by
  have h := congrArg (fun i : Int => (i:Rat)*eps r) tr
  have b := (scaling hr).2.1
  have := congrArg (fun t => t*eps r) h
  have := congrArg (fun t => t*((p:Rat)+q+w-27)) b
  have := congrArg (fun t => t*((p:Rat)+q+w-27)*eps r) b
  have := congrArg (fun t => t*eps r) b
  unfold U X cost rate
  grind

theorem identity (a : Arrival r L x y z R p q w) :
    part 1 9 r x y z p q w = rate r*(cost 9 r p q w:Rat)-half 9 r x p L := by
  have e1 := mass (T:=9) (L:=L) (x:=x) (y:=y) (p:=p)
    (by have := a.tr;have := a.l;omega) a.hr a.hp
  have e2 := mass (T:=9) (L:=x) (x:=y) (y:=z) (p:=q) (by have := a.tr;omega) a.hr a.hq
  have := triple (p:=p) (w:=w) a.hr a.tr
  unfold part edge;grind

theorem reduction (a : Arrival r L x y z R p q w) (sz : z≤2*r) :
    rate r*((r:Rat)-3-z/2)≤part 1 9 r x y z p q w := by
  obtain ⟨he,hr,_⟩:=scaling a.hr
  have tt := congrArg (fun i : Int => (i:Rat)*eps r) a.tr
  have hh := congrArg (fun i : Int => (i:Rat)*eps r) a.l
  have k:=estimate a sz (eps r) (X r x) (X r y) (X r z) he hr rfl rfl rfl
  have res:=compare (Y:=X r y) (g r x p) (X r L) (by have := Rat.intCast_le_intCast.mpr a.hp;grind)
    (gap r x a.hp) (by unfold X;grind) (by unfold X;grind) k
  have := congrArg (fun t => t*((p:Rat)+q+w-28)) hr
  have := congrArg (fun t => t*((p:Rat)+q+w-28)*eps r) hr
  rw [identity a]
  unfold X at res
  unfold rate cost half X;grind

theorem solo (a : Arrival r L x y z R p q w) :
    rate r*pledge r z≤part 1 9 r x y z p q w := by
  have j := payment9 a.hr a.hL a.hR a.hx a.hy a.hz a.hp a.hq a.hw a.tr a.l a.b a.first a.last a.hs a.out
  have v : 0≤stock r R z := by
    have := Rat.intCast_le_intCast.mpr a.hr
    have := nn (show 0≤((r:Rat)-1)/4 by grind)
      (show 0≤max 0 (budget 9 r R z (gate r R z)) by simp only [Rat.max_def];grind)
    unfold stock provision;simp only [Rat.max_def];grind
  have := nn (scaling a.hr).2.2 v
  have b := unmarked (T:=9) a.hr a.hp a.hq (by
    have:=a.hs;have:=a.tr;have:=a.hq;have:=a.hR;unfold sector at *;unfold lit;omega) a.first a.hx a.hy
  have po : 0≤part 1 9 r x y z p q w := by unfold single at j;unfold part;grind
  unfold pledge
  simp only [Rat.max_def]
  split
  · exact reduction a (by
      by_cases t : z≤2*r
      · exact t
      have := Rat.intCast_lt_intCast.mpr (show 2*r<z by omega)
      grind)
  grind

end E612.Beam
