import BeamSolo
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {v C : Int}

def four (r v p q w L : Int) := r*v-L+cost 9 r p q w

theorem harmonic (hr : 16≤r) (hp : 1≤p) (hq : 1≤q)
    (x0 : 13*r<x) (y0 : 13*r<y) (pair : q*x+p*y≤2*r*p*q) :
    27≤p+q ∧ (p+q=27 → p≤16 ∧ q≤16) := by
  have p0 : 0<p := hp
  have q0 : 0<q := hq
  have := Int.mul_pos p0 (show 0<y-13*r by omega)
  have := Int.mul_pos q0 (show 0<x-13*r by omega)
  have b : 13*(p+q)<2*p*q := Int.lt_of_mul_lt_mul_left (a:=r) (by grind) (by omega)
  have h : 27≤p+q := by
    by_cases v : p+q≤26
    · have := Int.mul_nonneg (show 0≤p+q by omega) (show 0≤26-p-q by omega)
      have z : 0≤(p-q)*(p-q) := by
        by_cases t : q≤p
        · exact Int.mul_nonneg (by omega) (by omega)
        have := Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q-p by omega);grind
      grind
    omega
  refine ⟨h,?_⟩
  intro m
  constructor
  · by_cases t : 17≤p
    · have := Int.mul_nonneg (show 0≤p-17 by omega) (show 0≤p-10 by omega)
      have := congrArg (fun z => z*p) m;grind
    omega
  by_cases t : 17≤q
  · have := Int.mul_nonneg (show 0≤q-17 by omega) (show 0≤q-10 by omega)
    have := congrArg (fun z => z*q) m;grind
  omega

theorem joint (hr : 16≤r) (hp : 1≤p) (hq : 1≤q)
    (hv : 1≤v) (hw : 1≤w) (hz : 1≤z) (hL : 1≤L)
    (x0 : 13*r+v≤x) (y0 : 13*r+w≤y) (pair : q*x+p*y≤2*r*p*q)
    (e : x+y+z=27*r-9+q) (l : L+q=z+p) :
    pledge r L+pledge r z ≤ (four r v p q w L:Rat) := by
  obtain ⟨b,c⟩ := harmonic hr hp hq (show 13*r<x by omega) (show 13*r<y by omega) pair
  have e2 : 2*four r v p q w L =
      (2*r-1)*(v+p+q+w-27)-9+v+w-L-z := by
    unfold four cost;grind
  have m2 : 4*r-9-L-z≤2*four r v p q w L := by
    have := Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤v+p+q+w-29 by omega)
    grind
  have tt := Rat.intCast_le_intCast.mpr m2
  have := Rat.intCast_le_intCast.mpr hL
  have := Rat.intCast_le_intCast.mpr hz
  by_cases m : 30≤v+p+q+w
  · have hh : 2*r-8≤four r v p q w L := by
      have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤v+p+q+w-30 by omega)
      have j : q+L≤r-9+p+q-v-w := by omega
      unfold four cost;grind
    have := Rat.intCast_le_intCast.mpr hh
    have := Rat.intCast_le_intCast.mpr hr
    unfold pledge;simp only [Rat.max_def];grind
  have := c (by omega)
  have := Rat.intCast_le_intCast.mpr (show L≤2*r-6 by omega)
  have := Rat.intCast_le_intCast.mpr (show z≤2*r-6 by omega)
  unfold pledge;simp only [Rat.max_def];grind

end E612.Beam
