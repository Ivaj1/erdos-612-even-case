import Odd.JointTree
import Odd.AdaptiveGlobal

/-! Extend the triangular chart to the whole periodic plane. The corrections
are the pointwise maximum of the three rotated witnesses. This works even
when a triangle is invariant under rotation. -/
namespace E612.Odd.Joint
open E612.Odd.Adaptive
set_option maxHeartbeats 2000000
variable {ρ : Spec} {P : ℕ → ℕ} {i j k s p q : ℕ}

theorem rise_bounds (sz : Sized ρ) (anc : Anchor P) (r : Rows ρ P 60) (h : i+j+k+1=2848) :
    33423 ≤ 65536+(shape P i (j+1)-shape P i j) ∧
    65536+(shape P i (j+1)-shape P i j) ≤ 131071 := by
  obtain ⟨_,_,_,_,_,a⟩ := every sz anc r (s:=0) (I:=i) (J:=j) (K:=k) (by omega) (by decide)
  have := a.1
  have := a.2.1
  rw [shape_lower P (by omega),shape_lower P (by omega),
      show 2848-i-(j+1)=k by omega,show 2848-i-j=k+1 by omega]
  simp only [S,ite_true,add_zero,Nat.sub_zero] at *
  omega

theorem all_slopes (sz : Sized ρ) (anc : Anchor P) (r : Rows ρ P 60) (x l : ℤ) :
    33423 ≤ 65536+Grid.slope (plane P) x l ∧
    65536+Grid.slope (plane P) x l ≤ 131071 := by
  let i := rem (x+l%2)
  let j := rem (l/2)
  have hi : i < 2848 := by unfold i rem; omega
  have hj : j < 2848 := by unfold j rem; omega
  rw [Grid.slope,height_pair P (i:=i) (j:=j) rfl rfl,rep_plane P (i:=i) (j:=j) rfl rfl]
  by_cases lo : i+j < 2848
  · exact rise_bounds sz anc r (k:=2847-i-j) (by omega)
  have h := rise_bounds sz anc r (i:=2848-i) (j:=2848-(j+1)) (k:=i+j-2848) (by omega)
  rw [shape_upper P (by omega) (by omega) (by omega),
      shape_upper P (by omega) (by omega) (by omega)]
  rw [shape_lower P (by omega),shape_lower P (by omega),
    show 2848-(j+1)+1=2848-j by omega,
    show 2848-(2848-i)-(2848-j)=i+j-2848 by omega,
    show 2848-(2848-i)-(2848-(j+1))=i+(j+1)-2848 by omega] at h
  have e := V_swap P (2848-j) (2848-i) (i+j-2848)
  have f := V_swap P (2848-(j+1)) (2848-i) (i+(j+1)-2848)
  omega

end E612.Odd.Joint
