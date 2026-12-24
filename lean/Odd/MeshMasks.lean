import Odd.MeshFast
import Odd.MeshSound

/-! Correctness of the lane masks. A lane is retained for every possible
step. The one-layer and weighted two-layer bounds use both affine tests. -/
namespace E612.Odd.Mesh.Fast
open E612.Words
variable {p : Params} {k j l u w : ℕ}

def xp (p : Params) (k : ℕ) := k%p.cap+1
def yp (p : Params) (k : ℕ) := k/p.cap+1

theorem packed_has (p : Params) (f : ℕ → ℕ → ℕ) :
    Has (size p) (packed p f) (fun k => f (xp p k) (yp p k)) := by
  unfold Has packed xp yp
  simpa only [one_mul,xp,yp] using (assemble_eq 1 (size p)
    (fun k => f (xp p k) (yp p k)) (fun k => f (xp p k) (yp p k))
    (by intros; simp [pack])).symm

theorem X_has (p : Params) : Has (size p) (X p) (xp p) := across_has p.cap (· + 1)
theorem Y_has (p : Params) : Has (size p) (Y p) (yp p) := down_has p.cap (· + 1)

theorem index_bounds (hp : Fits p) (hk : k < size p) :
    1 ≤ xp p k ∧ xp p k ≤ 60 ∧ 1 ≤ yp p k ∧ yp p k ≤ 60 := by
  obtain ⟨_,_,_,hc,hc',_⟩ := hp
  have x := Nat.mod_lt k hc
  have y := (Nat.div_lt_iff_lt_mul hc).mpr (show k < p.cap*p.cap from hk)
  unfold xp yp; exact ⟨Nat.succ_pos _,by omega,Nat.succ_pos _,by omega⟩

theorem threshold_ok (hp : Fits p) (hrank : 0 < p.rank) {a b z : ℕ} (ha : a ≤ 262143) (h : ok p a b z = true) :
    a ≤ threshold p b z := by
  obtain ⟨_,ht,_,_,_,_⟩ := hp
  simp only [ok,Bool.or_eq_true,Nat.ble_eq] at h
  refine le_min ha ?_
  rcases h with h|h
  · exact (Nat.le_div_iff_mul_le (by positivity : 0 < 3*p.t)).mpr
      (by rw [mul_comm]; exact h) |>.trans (le_max_left _ _)
  · have hr : 0 < 3*p.t*3*p.rank+3*p.h := by positivity
    exact ((Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; exact h)).trans (le_max_right _ _)

theorem split_mask (hp : Fits p) (hk : k < size p) (hw : yp p k < p.cap) :
    flag (ge (size p) (C p (p.cap-1)) (Y p)) k :=
  (flag_ge (Has.const _ _) (Y_has p) (fun _ _ => by unfold H Fits at *; omega)
    (fun i hi => by have := index_bounds hp hi; unfold H; omega) hk).mpr (by omega)

theorem outer_mask (hp : Fits p) (hrank : 0 < p.rank) (hk : k < size p) (hj : j < p.n)
    (he : ok p j (yp p k) 1 = true) :
    flag (ge (size p) (down p.cap (fun a => threshold p (a+1) 1)) (C p j)) k := by
  apply (flag_ge (down_has p.cap _) (Has.const (size p) j)
    (fun _ _ => by unfold threshold H; omega)
    (fun _ _ => by unfold Fits H at *; omega) hk).mpr
  exact threshold_ok hp hrank (by unfold Fits at hp; omega) he

def lhs (p : Params) (j l : ℕ) (k : ℕ) :=
  yp p k * src p j l + xp p k * j + min (xp p k) (yp p k)*(l%2)

theorem lhs_le (hp : Fits p) (hk : k < size p) (hj : j < p.n) :
    lhs p j l k ≤ 262143 := by
  have hx := index_bounds hp hk
  have hn := hp.1
  have h₀ := Nat.mul_le_mul hx.2.2.2 (show src p j l ≤ 1024 by unfold src; omega)
  have h₁ := Nat.mul_le_mul hx.2.1 (show j ≤ 1024 by omega)
  have h₂ := Nat.mul_le_mul (show min (xp p k) (yp p k) ≤ 60 by omega) (show l%2 ≤ 1 by omega)
  unfold lhs; omega

theorem take_ok (hp : Fits p) (hrank : 0 < p.rank) (hk : k < size p) (hj : j < p.n)
    (hw : yp p k < p.cap) (he : ok p j (yp p k) 1 = true)
    (hf : xp p k = p.cap ∨ pair p j l (xp p k) (yp p k) = true) :
    flag (take p j l) k := by
  unfold take
  refine flag_and.mpr ⟨flag_and.mpr ⟨split_mask hp hk hw,outer_mask hp hrank hk hj he⟩,?_⟩
  have base : Has (size p)
      (Y p*src p j l+X p*j+packed p min*(l%2)) (lhs p j l) :=
    (((Y_has p).mul _).add ((X_has p).mul _)).add ((packed_has p min).mul _)
  have f₁ : ∀ i < size p, capPair p (xp p i) (yp p i) < H := by
    intro i hi; unfold capPair threshold H; split <;> omega
  have f₂ : ∀ i < size p, lhs p j l i < H := by
    intro i hi; have := lhs_le (l:=l) hp hi hj; unfold H; omega
  apply (flag_ge (packed_has p (capPair p)) base f₁ f₂ hk).mpr
  unfold capPair
  split
  · exact lhs_le hp hk hj
  next h =>
    apply threshold_ok hp hrank (lhs_le hp hk hj)
    have h' := hf.resolve_left h
    unfold pair at h'
    unfold lhs
    rw [mul_comm (yp p k), mul_comm (xp p k) j,mul_comm (min _ _),
      show min (xp p k) (yp p k) = yp p k-(yp p k-xp p k) by omega]
    exact h'

end E612.Odd.Mesh.Fast
