import OakDivide
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable {s w a : Int}

theorem strictEnd (hr : t≤r) (hp : 1≤p) (hw : 1≤w) (e : w≤p) (l : p+w=2*t-1)
    (g : 0<a) (hx : 0≤x) (hy : 0≤y)
    (f : x+y≤2*r*a) (u : p*x-w*y≤(4*t-3-p)*a) :
    (2*t-2)*(x+y)+2*(p-w)*(x-y) < (4*r*t-4*t+4*w)*a := by
  by_cases h : (2*t-2)*(x+y)+2*(p-w)*(x-y) < (4*r*t-4*t+4*w)*a
  · exact h
  have t0 : 2≤t := by omega
  have j:=Int.mul_le_mul_of_nonneg_right hr (show 0≤a by omega)
  have wa:=Int.mul_pos (show 0<w by omega) g
  have d : 2*w*a≤(p-w)*(x-y) := by
    have :=Int.mul_le_mul_of_nonneg_left f (show 0≤2*t-2 by omega)
    grind
  have d0 : y<x := by
    by_cases b : x≤y
    · have :=Int.mul_le_mul_of_nonneg_left b (show 0≤p-w by omega);grind
    omega
  have v : (p-w)*(x-y)≤(4*t-3-p)*a := by
    have :=Int.mul_nonneg (show 0≤w by omega) hx
    have :=Int.mul_nonneg (show 0≤p-w by omega) hy
    have :=Int.mul_nonneg (show 0≤w by omega) (show 0≤x-y by omega)
    have :=Int.mul_nonneg (show 0≤p-w by omega) hy
    grind
  have k : (2*r-2)*a<x+y := by
    by_cases m : x+y≤(2*r-2)*a
    · have :=Int.mul_le_mul_of_nonneg_left m (show 0≤2*t-2 by omega)
      have :=Int.mul_le_mul_of_nonneg_right (show 2*t-1≤p+w by omega) (show 0≤a by omega)
      have :=Int.mul_le_mul_of_nonneg_right (show p+w≤2*t-1 by omega) (show 0≤a by omega)
      grind
    omega
  have y0 : (t-1)*a<x := by grind
  have k0 : p-w<3 := by
    by_cases k1 : 3≤p-w
    · have :=Int.mul_le_mul_of_nonneg_right k1 hx
      have :=Int.mul_le_mul_of_nonneg_right (show t≤p by omega) (show 0≤a by omega)
      have :=Int.mul_nonneg (show 0≤w by omega) (show 0≤x-y by omega)
      grind
    omega
  have h0 : p=t ∧ w=t-1:=by omega
  obtain ⟨rfl,rfl⟩:=h0
  have i : 2*(p-1)*a≤x-y:=by grind
  have :=Int.mul_le_mul_of_nonneg_left i (show 0≤p by omega)
  have :=Int.mul_nonneg (show 0≤p-2 by omega)
    (Int.mul_nonneg (show 0≤p-1 by omega) (show 0≤a by omega))
  have :=Int.mul_pos (show 0<p-1 by omega) g
  grind
end E612.Oak
