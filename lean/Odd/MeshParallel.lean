import Odd.MeshCompare
import Odd.MeshBound

/-! The packed verifier discharges the same soundness obligations as the
scalar checker. No assumptions on the correction labels are required. -/
namespace E612.Odd.Mesh.Fast
open Grid
variable {p : Params} {T : Data p}

theorem Checked.grid (h : Checked T) : T.GridOK := by
  intro i j hi hj
  have item := atIndex (Bool.and_eq_true_iff.mp (h j hj)).1 hi
  simpa only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] using item

set_option maxHeartbeats 1500000 in
theorem sound (h : Checked T) (small : Fits p) (hrank : 0 < p.rank) : Sound T := by
  refine ⟨h.grid,?_⟩
  intro j l u w b f hp hj hj' hl hl' hu hu' hw hw' hf ho ho' he
  let J := j.toNat
  let L := l.toNat
  let U := u.toNat
  let W := w.toNat
  let k := (W-1)*p.cap+(U-1)
  have eJ : (J:ℤ) = j := by unfold J; omega
  have eW : (W:ℤ) = w := by unfold W; omega
  have eL : (L:ℤ) = l := by unfold L; omega
  have eU : (U:ℤ) = u := by unfold U; omega
  have hj₀ : J < p.n := by omega
  have wL : L < width p J := by unfold width; omega
  have hcap : 0 < p.cap := by omega
  have h₀ : U-1 < p.cap := by omega
  have hk : k < size p := by
    have := Nat.mul_le_mul_right p.cap (show W ≤ p.cap by omega)
    rw [show W = W-1+1 by omega,add_mul,one_mul] at this
    unfold k size
    omega
  have hu₀ : xp p k = U := by
    unfold xp k; rw [Nat.mul_comm (W-1),Nat.mul_add_mod,Nat.mod_eq_of_lt h₀]; omega
  have hw₀ : yp p k = W := by
    unfold yp k; rw [add_comm ((W-1)*p.cap), Nat.add_mul_div_right _ _ hcap,Nat.div_eq_of_lt h₀]; omega
  have outer : ok p J W 1 = true := by
    rw [ok_iff,eJ,eW]; exact hf.1
  have pair₀ : U = p.cap ∨ pair p J L U W = true := by
    rw [pair_iff wL,eJ,eL,eU,eW]; exact or_iff_not_imp_left.mpr
      fun ht => hf.2.resolve_left (by omega)
  have hmask := take_ok (l:=L) small hrank hk hj₀ (by omega)
    (by rw [hw₀]; exact outer) (by rw [hu₀,hw₀]; exact pair₀)
  have hc := atIndex (Bool.and_eq_true_iff.mp (h J hj₀)).2 wL
  have hf₀ : f.toNat < width p J := by unfold width; omega
  have hbetween : Between p L (yp p k) f.toNat b.toNat := by unfold Between; omega
  have h₁ := local_step small hk hc hmask hf₀ hbetween
  rw [hu₀,hw₀] at h₁
  have cmp : T.G (ix p j l) (2*j+l%2) u + p.t*(T.rise J b.toNat:ℤ) ≤
      T.G j f w + W*(T.rise J b.toNat:ℤ) := by
    unfold Data.G
    rw [show (ix p j l).toNat = src p J L by unfold ix src; omega,
      show (2*j+l%2).toNat = 2*J+L%2 by omega]
    exact_mod_cast h₁
  rw [Data.GridOK.rise_eq h.grid hp,eJ,Int.toNat_of_nonneg (by omega : 0 ≤ b),eW] at cmp
  linarith only [cmp]

theorem claim {r : ℕ} (h : Checked T) (hp : p.Ready) (small : Fits p) (hr : p.rank ≤ r) :
    Claim r (p.t*(3*r-1)) :=
  from_sound (sound h small (by have := hp.2.1; omega)) hp hr

end E612.Odd.Mesh.Fast
