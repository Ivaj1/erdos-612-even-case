import Odd.MeshSound

/-! A checked row controls every traversed triangle, including endpoints. -/
namespace E612.Odd.Mesh
open Grid
variable {p : Params} {T : Data p} {j l w u b f : ℤ}

private theorem decreasing {x y a n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ n)
    (e : loop (fun u => Nat.ble (entry a (u+2)) (entry a (u+1))) (n-1) = true) :
    entry a y ≤ entry a x := by
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y h ih =>
    have step := atIndex e (i:=y-1) (by omega)
    rw [Nat.ble_eq,show y-1+2=y+1 by omega,show y-1+1=y by omega] at step
    exact step.trans (ih (by omega))

theorem Data.Checked.transfer (h : T.Checked) (hp : p.Regular)
    (hj : 0 ≤ j) (hj' : j < p.n) (hl : 0 ≤ l) (hl' : l < 2*(p.n:ℤ)-1-2*j)
    (hu : 1 ≤ u) (hu' : u ≤ p.cap) (hw : 1 ≤ w) (hw' : w < p.cap)
    (hf : feasible p j l u w) (ho : 0 ≤ f) (ho' : f < 2*(p.n:ℤ)-1-2*j)
    (he : (w < p.t ∧ l-2 ≤ f ∧ f ≤ b ∧ b ≤ l) ∨
      (p.t < w ∧ l ≤ b ∧ b ≤ f ∧ f ≤ l+2) ∨ (w = p.t ∧ f = l ∧ b = l)) :
    T.G (ix p j l) (2*j+l%2) u - T.G j f w ≤ (w-p.t)*(p.den+slope T.P j b) := by
  let J := j.toNat
  let L := l.toNat
  let W := w.toNat
  let C := T.cut J L W
  have eJ : (J:ℤ) = j := by unfold J; omega
  have eW : (W:ℤ) = w := by unfold W; omega
  have eL : (L:ℤ) = l := by unfold L; omega
  have wL : L < width p J := by unfold width; omega
  have row := h J (by omega)
  rw [Data.row,Bool.and_eq_true] at row
  have cell := Bool.and_eq_true_iff.mp (atIndex row.2 wL)
  have cond := atIndex cell.2 (i:=W-1) (by omega)
  have outer : ok p J W 1 = true := by
    rw [ok_iff,eJ,eW]; exact hf.1
  simp only [show W-1+1=W by omega,Data.edge,ite_eq_left outer,Bool.and_eq_true,
    Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,Bool.not_eq_true'] at cond
  have cut : 1 ≤ C ∧ C ≤ u.toNat := by
    rcases cond.1 with h1|⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    · change C = 1 at h1; omega
    change 2 ≤ C at h1
    change C ≤ p.cap at h2
    refine ⟨by omega,?_⟩
    by_contra! hlt
    have e : (src p J L:ℤ) = ix p j l := by unfold src ix; omega
    have ht := pair_mono hp (show 1 ≤ ix p j l by omega) hu
      (show u ≤ (↑(C-1:ℕ):ℤ) by omega) hw (hf.2.resolve_left (by omega))
    suffices pair p J L (T.cut J L W-1) W = true by rw [h4] at this; contradiction
    rw [pair_iff wL,eJ,eL,eW]
    exact ht
  have top : T.G (ix p j l) (2*j+l%2) u ≤ (T.source J L C:ℤ) := by
    have d := decreasing cut.1 cut.2 (by omega : u.toNat ≤ p.cap) (Bool.and_eq_true_iff.mp cell.1).2
    unfold Data.G Data.source Data.g
    rw [show (ix p j l).toNat = src p J L by unfold ix src; omega,
      show (2*j+l%2).toNat = 2*J+L%2 by omega]
    exact_mod_cast min_le_min_left p.budget d
  obtain ⟨a,z,ha,hz,ea,ez,side⟩ :
      ∃ a z : ℕ, a < 3 ∧ z < a+1 ∧ jump p L W a = f.toNat ∧
        jump p L W z = b.toNat ∧ (p.t ≤ W ∨ a ≤ L) := by
    rcases he with h₁|h₂|h₃
    · refine ⟨(l-f).toNat,(l-b).toNat,by omega,by omega,?_,?_,by omega⟩ <;>
        unfold jump <;> split_ifs <;> omega
    · refine ⟨(f-l).toNat,(b-l).toNat,by omega,by omega,?_,?_,by omega⟩ <;>
        unfold jump <;> split_ifs <;> omega
    · refine ⟨0,0,by omega,by omega,?_,?_,by omega⟩ <;>
        unfold jump <;> split_ifs <;> omega
  have e := atIndex cond.2 ha
  have bound : f.toNat < width p J := by unfold width; omega
  simp only [ea,ite_eq_left (And.intro side bound)] at e
  have last := atIndex e hz
  rw [ez,Nat.ble_eq] at last
  have cmp : (T.source J L C:ℤ) + p.t*(T.rise J b.toNat:ℤ) ≤
      T.G j f w + W*(T.rise J b.toNat:ℤ) := by
    unfold Data.G
    exact_mod_cast last
  have hg : T.GridOK := h.grid
  rw [hg.rise_eq hp,eJ,Int.toNat_of_nonneg (by omega : 0 ≤ b),eW] at cmp
  linarith only [top,cmp]

structure Sound (T : Data p) : Prop where
  grid : T.GridOK
  transfer : ∀ {j l u w b f : ℤ} (_hp : p.Regular)
    (_hj : 0 ≤ j) (_hj' : j < p.n) (_hl : 0 ≤ l) (_hl' : l < 2*(p.n:ℤ)-1-2*j)
    (_hu : 1 ≤ u) (_hu' : u ≤ p.cap) (_hw : 1 ≤ w) (_hw' : w < p.cap)
    (_hf : feasible p j l u w) (_ho : 0 ≤ f) (_ho' : f < 2*(p.n:ℤ)-1-2*j)
    (_he : (w < p.t ∧ l-2 ≤ f ∧ f ≤ b ∧ b ≤ l) ∨
      (p.t < w ∧ l ≤ b ∧ b ≤ f ∧ f ≤ l+2) ∨ (w = p.t ∧ f = l ∧ b = l)),
    T.G (ix p j l) (2*j+l%2) u - T.G j f w ≤ (w-p.t)*(p.den+slope T.P j b)

theorem Data.Checked.sound (h : T.Checked) : Sound T := ⟨h.grid,h.transfer⟩

end E612.Odd.Mesh
