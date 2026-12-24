import Odd.StillCheck
import Odd.MeshParallel

namespace E612.Odd.Mesh.Still
open E612.Words Fast Grid
variable {p : Params} {T : Data p} {j l k : ℕ}

theorem point (hp : Fits p) (hk : k < size p) (ht : cell T j l = true)
    (active : flag (take p j l) k) :
    T.source j l (xp p k)+p.t*T.rise j l + (if yp p k = p.t then 0 else 1) ≤
      T.g j l (yp p k)+yp p k*T.rise j l := by
  let d := T.rise j l
  have hd : d ≤ 69631 := size_rise T hp j l
  change T.source j l (xp p k)+p.t*d+(if yp p k = p.t then 0 else 1) ≤
    T.g j l (yp p k)+yp p k*d
  have ha : Has (size p) (headWord T j l) (fun k => T.source j l (xp p k)) :=
    across_has p.cap _
  have hz : Has (size p) (tailWord T j l) (fun k => T.g j l (yp p k)) :=
    down_has p.cap _
  have hd₁ : ∀ i < size p, T.source j l (xp p i)+p.t*d < H := by
    intro i hi
    have := size_g T (src p j l) (2*j+l%2) (xp p i)
    have := Nat.mul_le_mul hp.2.2.1 hd
    unfold Data.source H; omega
  have hd₂ : ∀ i < size p, T.g j l (yp p i)+yp p i*d+bonus p (yp p i) < H := by
    intro i hi
    have := size_g T j l (yp p i)
    have := Nat.mul_le_mul (index_bounds hp hi).2.2.2 hd
    unfold H bonus; split <;> omega
  have hv : Has (size p) (down p.cap (fun a => bonus p (a+1))) (fun b => bonus p (yp p b)) :=
    down_has p.cap _
  unfold cell C at ht
  rw [Nat.beq_eq,Nat.and_assoc] at ht
  by_contra! h
  have bad : T.g j l (yp p k)+yp p k*d+bonus p (yp p k) ≤ T.source j l (xp p k)+p.t*d := by
    unfold bonus; split_ifs at * <;> omega
  exact clear ht hk (flag_and.mpr ⟨active,(flag_ge (ha.add (Has.const _ _))
    ((hz.add ((Y_has p).mul d)).add hv) hd₁ hd₂ hk).mpr bad⟩)

theorem Checked.grid (h : Checked T) : T.GridOK := by
  intro i j hi hj
  have item := atIndex (Bool.and_eq_true_iff.mp (h j hj)).1 hi
  simpa only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] using item

set_option maxHeartbeats 1500000 in
theorem transfer (h : Checked T) (small : Fits p) (hrank : 0 < p.rank)
    {j l u w : ℤ} (hp : p.Regular) (hj : 0 ≤ j) (hj' : j < p.n)
    (hl : 0 ≤ l) (hl' : l < 2*(p.n:ℤ)-1-2*j)
    (hu : 1 ≤ u) (hu' : u ≤ p.cap) (hw : 1 ≤ w) (hw' : w < p.cap)
    (hf : feasible p j l u w) :
    T.G (ix p j l) (2*j+l%2) u - T.G j l w + (if w = p.t then 0 else 1) ≤
      (w-p.t)*(p.den+slope T.P j l) := by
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
  have h₁ := point small hk hc hmask
  rw [hu₀,hw₀] at h₁
  have cmp : T.G (ix p j l) (2*j+l%2) u + p.t*(T.rise J L:ℤ) + (if w = p.t then 0 else 1) ≤
      T.G j l w + W*(T.rise J L:ℤ) := by
    unfold Data.G
    rw [show (ix p j l).toNat = src p J L by unfold ix src; omega,
      show (2*j+l%2).toNat = 2*J+L%2 by omega]
    by_cases hit : W = p.t
    · rw [ite_eq_left (by omega : w = p.t)]
      rw [ite_eq_left hit] at h₁
      exact_mod_cast h₁
    · rw [ite_eq_right (by omega : ¬w = p.t)]
      rw [ite_eq_right hit] at h₁
      exact_mod_cast h₁
  rw [Data.GridOK.rise_eq h.grid hp,eJ,eL,eW] at cmp
  linarith only [cmp]

end E612.Odd.Mesh.Still
