import Odd.AdaptiveTree
import Odd.Grid

/-! Extend the triangular chart to the whole periodic plane. The corrections
are the pointwise maximum of the three rotated witnesses. This works even
when a triangle is invariant under rotation. -/
namespace E612.Odd.Adaptive
set_option maxHeartbeats 2000000
variable {P : ℕ → ℕ} {i j k s p q : ℕ}

def rem (x : ℤ) := (x%2848).toNat

def shape (P : ℕ → ℕ) (i j : ℕ) : ℤ :=
  if i+j ≤ 2848 then V P i j (2848-i-j) else V P (2848-j) (2848-i) (i+j-2848)

def plane (P : ℕ → ℕ) (x y : ℤ) := shape P (rem x) (rem y)

theorem plane_limits (P : ℕ → ℕ) (x y : ℤ) : 0 ≤ plane P x y ∧ plane P x y ≤ 16777215 := by
  unfold plane shape
  split
  · have := V_le P (rem x) (rem y) (2848-rem x-rem y)
    omega
  · have := V_le P (2848-rem y) (2848-rem x) (rem x+rem y-2848)
    omega

theorem cycle (P : ℕ → ℕ) (x y : ℤ) : plane P x y = plane P y (2848-x-y) := by
  unfold plane shape
  by_cases lo : rem x+rem y ≤ 2848
  · rw [ite_eq_left lo]
    by_cases zero : rem x + rem y = 0
    · have h : rem x = 0 ∧ rem y = 0 ∧ rem (2848-x-y) = 0 := by unfold rem at *; omega
      rw [h.1,h.2.1,h.2.2,ite_eq_left (by decide)]
    have e : rem (2848-x-y) = 2848-rem x-rem y := by unfold rem at *; omega
    rw [e,ite_eq_left (by omega),show 2848-rem y-(2848-rem x-rem y) = rem x by omega,
      V_rotate P (rem x)]
  · have h : rem x < 2848 ∧ rem y < 2848 := by unfold rem; omega
    have e : rem (2848-x-y) = 5696-rem x-rem y := by unfold rem at *; omega
    rw [ite_eq_right lo,e,ite_eq_right (by omega),
        show 2848-(5696-rem x-rem y) = rem x+rem y-2848 by omega,
        show rem y+(5696-rem x-rem y)-2848 = 2848-rem x by omega,
        V_rotate P (rem x+rem y-2848)]

theorem rep_plane (P : ℕ → ℕ) {x y : ℤ} (hx : rem x=i) (hy : rem y=j) :
    plane P x y = shape P i j := by rw [plane,hx,hy]

theorem shape_lower (P : ℕ → ℕ) (h : i+j ≤ 2848) :
    shape P i j = V P i j (2848-i-j) := by rw [shape,ite_eq_left h]

theorem shape_upper (P : ℕ → ℕ) (hi : i ≤ 2848) (_hj : j ≤ 2848) (h : 2848 ≤ i+j) :
    shape P i j = V P (2848-j) (2848-i) (i+j-2848) := by
  unfold shape
  split
  · rw [show 2848-i-j=i+j-2848 by omega,show 2848-j=i by omega,show 2848-i=j by omega]
  · rfl

theorem height_pair (P : ℕ → ℕ) {x y : ℤ} (hx : rem x=i) (hy : rem y=j) :
    plane P x (y+1) = shape P i (j+1) := by
  by_cases e : j+1=2848
  · have h : i < 2848 := by unfold rem at *; omega
    have eq : rem (y+1) = 0 := by unfold rem at *; omega
    rw [rep_plane P hx eq,e,shape_lower P (by omega),shape_upper P (by omega) (by omega) (by omega)]
    rw [show 2848-2848=0 by decide,show i+2848-2848=i by omega,Nat.sub_zero,V_rotate P i]
  exact rep_plane P hx (by unfold rem at *; omega)

theorem slope_eq (P : ℕ → ℕ) (h : i+j+k+1+s=2848) (hs : s ≤ 1) :
    65536 + Grid.slope (plane P) j (2*(k:ℤ)+s) = S P j k i s := by
  unfold Grid.slope
  have e : rem ((j:ℤ)+(2*k+s)%2)=j+s := by unfold rem; omega
  have f : rem ((2*(k:ℤ)+s)/2)=k := by unfold rem; omega
  rw [height_pair P e f, rep_plane P e f,shape_lower P (by omega),shape_lower P (by omega)]
  unfold S
  rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
  · simp only [add_zero,Nat.sub_zero,ite_true]
    rw [show 2848-j-(k+1)=i by omega,show 2848-j-k=i+1 by omega]
    omega
  · simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [show 2848-(j+1)-(k+1)=i by omega,show 2848-(j+1)-k=i+1 by omega]
    omega

theorem rise_bounds (anc : Anchor P) (r : Rows P 60) (h : i+j+k+1=2848) :
    33423 ≤ 65536+(shape P i (j+1)-shape P i j) ∧
    65536+(shape P i (j+1)-shape P i j) ≤ 131071 := by
  obtain ⟨_,_,_,_,_,a⟩ := every anc r (s:=0) (I:=i) (J:=j) (K:=k) (by omega) (by decide)
  have := a.1
  have := a.2.1
  rw [shape_lower P (by omega),shape_lower P (by omega),
      show 2848-i-(j+1)=k by omega,show 2848-i-j=k+1 by omega]
  simp only [S,ite_true,add_zero,Nat.sub_zero] at *
  omega

theorem all_slopes (anc : Anchor P) (r : Rows P 60) (x l : ℤ) :
    33423 ≤ 65536+Grid.slope (plane P) x l ∧
    65536+Grid.slope (plane P) x l ≤ 131071 := by
  let i := rem (x+l%2)
  let j := rem (l/2)
  have hi : i < 2848 := by unfold i rem; omega
  have hj : j < 2848 := by unfold j rem; omega
  rw [Grid.slope,height_pair P (i:=i) (j:=j) rfl rfl,rep_plane P (i:=i) (j:=j) rfl rfl]
  by_cases lo : i+j < 2848
  · exact rise_bounds anc r (k:=2847-i-j) (by omega)
  have h := rise_bounds anc r (i:=2848-i) (j:=2848-(j+1)) (k:=i+j-2848) (by omega)
  rw [shape_upper P (by omega) (by omega) (by omega),
      shape_upper P (by omega) (by omega) (by omega)]
  rw [shape_lower P (by omega),shape_lower P (by omega),
    show 2848-(j+1)+1=2848-j by omega,
    show 2848-(2848-i)-(2848-j)=i+j-2848 by omega,
    show 2848-(2848-i)-(2848-(j+1))=i+(j+1)-2848 by omega] at h
  have e := V_swap P (2848-j) (2848-i) (i+j-2848)
  have f := V_swap P (2848-(j+1)) (2848-i) (i+(j+1)-2848)
  omega

end E612.Odd.Adaptive
