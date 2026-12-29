import NessLoss
namespace E612.Ness
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Crag Hill Bank Spire
open Burr (Ht Loc Face Aux facesFit Last conic)
open Burr (Finish coords coordsD coordsH coordsZ relabel level)

theorem reduce (hr : 2000≤r) (pr : scalar) : Crag.holds r := by
  intro A B C D M N K y z R p q w g l v j
  obtain ⟨i,d,h,i0,e,u,f⟩:=Burr.finalChoice (Bank.ends l).2.1 j v
  obtain ⟨a,X,Y,s,n,t,o,F,G,m0,n0,H,Q⟩:=choose i (score (2945*i*r) d h) l
  have p0 : 5890000≤2945*i*r := by
    have :=Int.mul_le_mul_of_nonneg_right i0 (show 0≤r by omega)
    grind
  by_cases sm : a< -14*(675*(2945*i*r))
  · have u0:=stable hr i0 sm F
    have v0:=stable hr i0 sm G
    have z0:=frozen hr i0 sm (Bank.ends G).2.1 v
    have :=g.2.1
    have h0:=Rat.intCast_le_intCast.mpr (show 0≤K+2*M by omega)
    have h1:=Rat.intCast_le_intCast.mpr (show 0≤p+q+w-27 by omega)
    unfold Sea.bill;split <;>first|omega|grind
  have rt : Shift (2945*(675*i)*r) a := by rw [coords];unfold Shift;omega
  obtain ⟨θ,ht⟩ : ∃ θ, Price (2945*(675*i)*r) a θ := by
    by_cases h : a≤3*(2945*(675*i)*r)
    · exact ⟨51,Or.inl ⟨rfl,h⟩⟩
    exact ⟨37,Or.inr ⟨rfl,by omega⟩⟩
  obtain ⟨T⟩:=pr _ _ _ rt ht
  obtain ⟨k,w⟩:=liftEnd θ e (fit u f H)
  rw [m0]
  apply oneRule hr g j v (by omega : 1≤675*i) T
    (relabel F (fun _ _ => lane i0)) (relabel G (fun _ _ => lane i0)) w
  rw [coords,coordsD,coordsH]
  rcases Q with t|t
  · exact Or.inl (hit t)
  exact Or.inr (hit t)

theorem nineWords (hr : 2000≤r) (s : scalar) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) : r*9*n≤HalfCore.total a 0 n :=
  Crag.nine hr (reduce hr s) pos pa pu ha hu tr cc
end E612.Ness
