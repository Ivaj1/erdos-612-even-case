import HeadlandLift
namespace E612.Headland
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Face Aux facesFit Last conic)
open Moor (Finish coords coordsD coordsH coordsZ relabel level)

theorem reduce (hr : 10000≤r) (pr : scalar) : Flint.holds r := by
  intro A B C D M N K y z R p q w g l v j
  obtain ⟨i,d,h,i0,e,u,f⟩:=Moor.finalChoice (Bank.ends l).2.1 j v
  obtain ⟨a,X,Y,s,n,t,o,F,G,m0,n0,H,Q⟩:=choose i (score (2945*i*r) d h) l
  have p0 : 29450000≤2945*i*r := by
    have :=Int.mul_le_mul_of_nonneg_right i0 (show 0≤r by omega)
    grind
  by_cases sm : 4*a< -5*(675*(2945*i*r))
  · have c : ∀ x y, Below r i a x y → Flint.band r x y ∧ Moor.mark r i x y≤ -675*(2945*i*r) := by
      intro x y le
      refine ⟨le.1,?_⟩
      have :=relate (d:=2945*i*(x-y)) (h:=i*phi r x y) (show 0≤2945*i*r by omega)
      have :=le.2;unfold mark at this;unfold Moor.mark;omega
    have :=relate (d:=d) (h:=h) (show 0≤2945*i*r by omega)
    obtain ⟨a0,U,q0⟩:=subroad (Bank.chain F G) c (show Moor.score (2945*i*r) d h≤ -675*(2945*i*r) by omega)
    rw [m0]
    exact Moor.below hr g j v i0 e u f U q0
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

theorem nineWords (hr : 10000≤r) (s : scalar) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) : r*9*n≤HalfCore.total a 0 n :=
  Flint.nine hr (reduce hr s) pos pa pu ha hu tr cc
end E612.Headland
