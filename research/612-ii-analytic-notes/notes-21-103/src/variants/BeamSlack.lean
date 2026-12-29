import PortShare
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {v C : Int}

def reach (r A B : Int) := max 0 (27*r-9-2*A-B-23)
def room (r A B : Int) := pledge r B + ((r:Rat)-1)/2*reach r A B
def reserve (r A B : Int) := min (room r A B) (max (bonus r A B) (max (pledge r B) (stock r A B)))

theorem leftOver (hr : 16≤r) (hp : 1≤p) (hq : 1≤q)
    (hv : 1≤v) (hw : 1≤w) (hz : 1≤z) (hL : 1≤L)
    (x0 : 13*r+v≤x) (y0 : 13*r+w≤y) (pair : q*x+p*y≤2*r*p*q)
    (e : x+y+z=27*r-9+q) (l : L+q=z+p) :
    pledge r L+pledge r z+((r:Rat)-1)/2*((v:Rat)+p+q+w-29) ≤ (four r v p q w L:Rat) := by
  obtain ⟨b,c⟩ := harmonic hr hp hq (show 13*r<x by omega) (show 13*r<y by omega) pair
  by_cases s : v+p+q+w=29
  · have := joint hr hp hq hv hw hz hL x0 y0 pair e l
    have j := congrArg (fun x : Int => (x:Rat)) s
    have := congrArg (fun t => t*(r:Rat)) j
    grind
  have t : 2*four r v p q w L =
      (2*r-1)*(v+p+q+w-27)-9+v+w-L-z := by unfold four cost;grind
  have h1 : 2*(r-3)-L+2*(r-3)-z+(r-1)*(v+p+q+w-29)+6*(v+p+q+w-29) ≤
      2*four r v p q w L := by
    have := Int.mul_nonneg (show 0≤r-6 by omega) (show 0≤v+p+q+w-29 by omega)
    grind
  have := Rat.intCast_le_intCast.mpr h1
  have := Rat.intCast_le_intCast.mpr (show 0≤v+p+q+w-29 by omega)
  have := Rat.intCast_le_intCast.mpr (show L-2*(r-3)≤6*(v+p+q+w-29) by omega)
  have := Rat.intCast_le_intCast.mpr (show z-2*(r-3)≤6*(v+p+q+w-29) by omega)
  have := Rat.intCast_le_intCast.mpr (show L+z-4*(r-3)≤6*(v+p+q+w-29) by omega)
  unfold pledge;simp only [Rat.max_def];grind

theorem across (hr : 16≤r) (hp : 1≤p) (hq : 1≤q)
    (hv : 1≤v) (hw : 1≤w) (hz : 1≤z) (hL : 1≤L)
    (h : sector r L C) (k : sector r R z)
    (pair : q*x+p*y≤2*r*p*q)
    (a : C+L+x=27*r-9+v) (b : L+x+y=27*r-9+p)
    (e : x+y+z=27*r-9+q) (f : y+z+R=27*r-9+w) :
    room r C L+room r R z ≤ (four r v p q w L:Rat) := by
  unfold sector at h k
  have x0 : 13*r+v≤x := by omega
  have y0 : 13*r+w≤y := by omega
  have := leftOver hr hp hq hv hw hz hL x0 y0 pair e (by omega)
  have t := (harmonic hr hp hq (show 13*r<x by omega) (show 13*r<y by omega) pair).1
  have t : reach r C L + reach r R z ≤ v+p+q+w-29 := by unfold reach;omega
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr t)
    (show 0≤((r:Rat)-1)/2 by have:=Rat.intCast_le_intCast.mpr hr;grind)
  unfold room;grind

theorem money (hr : 16≤r) (A B : Int) :
    pledge r B ≤ reserve r A B ∧ reserve r A B ≤ room r A B ∧ 0≤reserve r A B := by
  have := nn (show 0≤((r:Rat)-1)/2 by have:=Rat.intCast_le_intCast.mpr hr;grind)
    (Rat.intCast_le_intCast.mpr (show 0≤reach r A B by unfold reach;omega))
  unfold reserve room pledge;simp only [Rat.max_def,Rat.min_def];grind

theorem guarantee (a : Arrival r L x y z R p q w) :
    rate r*reserve r R z≤part 1 9 r x y z p q w := by
  have j := payment9 a.hr a.hL a.hR a.hx a.hy a.hz a.hp a.hq a.hw a.tr a.l a.b a.first a.last a.hs a.out
  have b := unmarked (T:=9) a.hr a.hp a.hq (by
    have:=a.hs;have:=a.tr;have:=a.hq;have:=a.hR;unfold sector at *;unfold lit;omega) a.first a.hx a.hy
  have h : rate r*stock r R z≤part 1 9 r x y z p q w := by unfold single at j;unfold part;grind
  have := solo a
  have := available a
  have := Rat.mul_le_mul_of_nonneg_left
    (show reserve r R z≤max (bonus r R z) (max (pledge r z) (stock r R z)) by unfold reserve;simp only [Rat.min_def];grind)
    (scaling a.hr).2.2
  simp only [Rat.max_def] at *;grind
end E612.Beam
