import FernRight
namespace E612.Fern
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem eastSide (hr : 16≤r) (a0 : 1≤a) (f0 : 1≤f) (uu0 : 1≤u) (vv0 : 1≤v)
    (xi : 1≤x ∧ x≤r-6) (yj : 1≤y ∧ y≤r-6) (k : Nat) (p0 : (k:Int)+1≤p)
    (d : 9*(k+1:Nat)≤p ∨ (short r k ∧ x+a≤16*r+f+p)) :
    value r x a u ≤ (2*r-1)*(360*(9*r-x+p-9*(k+1:Nat))) + value r y f v := by
  have roofX:=ceiling (r:=r) (x:=x) (a:=a) (u:=u)
  have baseY:=bottom (a:=f) (u:=v) hr (show y≤9*r by omega)
  have ht : 0≤2*r-1:=by omega
  by_cases h : 9*(k+1:Nat)≤p
  · have :=Int.mul_nonneg ht (show 0≤p-9*(k+1:Nat) by omega)
    grind
  obtain ⟨t,fg⟩:=d.resolve_left h
  unfold short at t
  by_cases h1 : 4*r≤f
  · have f1 : (2*r-1)*(484*r)≤value r y f v := by
      unfold value roof
      dsimp only
      have :=Int.mul_nonneg ht (show 0≤132*r+360*(9*r-y)-484*r by omega)
      refine Int.le_min.mpr ⟨by grind,Int.le_trans ?_ (Int.le_max_right _ _)⟩
      unfold raw coin
      rw [ite_eq_right (by omega : ¬r+4-y≤0)]
      have :=nonpos (a:=f) (h:=r+4-y) (by omega) (by omega)
      have :=Int.mul_le_mul_of_nonneg_left h1 ht
      have :=Int.mul_nonneg ht (show 0≤r+4-y by omega)
      grind
    have :=Int.mul_nonneg ht (show 0≤484*r-132*r+360*(p-9*(k+1:Nat)) by omega)
    grind
  have c:= (bound (h:=r+4-x) hr rfl (by omega) (by omega) a0 uu0).2
  have k1:=Int.mul_nonneg ht
    (show 0≤360*(9*r-x+p-9*(k+1:Nat))+132*r-(131*a+15*(r+3)) by omega)
  have k2:=Int.mul_nonneg ht (show 0≤9*r-x+p-9*(k+1:Nat) by omega)
  unfold value at *
  dsimp only at *
  refine Int.le_trans (Int.min_le_right _ _) (Int.max_le.mpr ⟨?_,?_⟩)
  · unfold base;grind
  grind

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field r aa uu lev)
include e

theorem double (i k : Nat) (xi : aa i≤r-6) (xj : aa (i+3*k+2)≤r-6)
    (bk : short r k ∨ 9*(k+1:Nat)≤sideSum uu i k) :
    book r aa uu lev i≤book r aa uu lev (i+3*k+2) := by
  obtain ⟨p,_,q,j⟩:=acrossTwo e i k
  have z:=eastSide e.hr (e.pos (i+1)) (e.pos (i+3*k+2+1)) (e.up i) (e.up (i+3*k+2))
      ⟨e.pos i,xi⟩ ⟨e.pos (i+3*k+2),xj⟩ k p (by
        rcases bk with l|l
        · exact j.imp_right (fun x=>⟨l,x⟩)
        exact .inl l)
  unfold book;rw [q];omega
end E612.Fern
