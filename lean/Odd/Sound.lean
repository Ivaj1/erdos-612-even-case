/- Adapted from Layer/Sound.lean for (ii), with h up to 42 and halved input costs. -/
import Odd.Check

/-! From the packed comparisons to pointwise inequalities. -/
namespace E612.Odd.Table
open Words
variable {T : Table} {i j u w x y z c e f s v : Nat}

theorem Checked.bounds (ok : T.Checked) :
    T.d ≤ 400 ∧ T.U ≤ 60 ∧ T.k ≤ 25 ∧ T.h ≤ 42 ∧
    T.h ≤ 2*(T.U+1) ∧ T.M + 2 ≤ 2*T.d ∧ T.R ≤ 460 ∧ T.N ≤ 212521 ∧ T.M ≤ 122 := by
  have h := ok.shape
  simp only [Table.shape, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr : T.R ≤ 460 := by unfold R; omega
  have hn := Nat.mul_le_mul (show T.R + 1 ≤ 461 by omega) (show T.R + 1 ≤ 461 by omega)
  unfold N M
  unfold M at h
  omega

theorem hC (T : Table) (i : Nat) : Has T.N (T.C i) (dig (T.C i)) := has_cut _ _ (by decide)
theorem hQ (T : Table) (i u : Nat) : Has T.N (T.Q i u) (dig (T.Q i u)) := has_cut _ _ (by decide)
theorem hA (T : Table) (i u : Nat) : Has T.N (T.A i u) (dig (T.A i u)) := has_cut _ _ (by decide)
theorem hAlign (T : Table) (i w : Nat) : Has T.N (T.align i w) (dig (T.align i w)) :=
  has_cut _ _ (by decide)
theorem hS (T : Table) (i : Nat) :
    Has T.N (T.S i) (fun j => dig (T.C i) j + dig (T.C (next i)) j) :=
  (T.hC i).add (T.hC (next i))
theorem hK (T : Table) (a : Nat) : Has T.N (T.const a) (fun _ => a) := Has.const _ _

theorem bC (i : Nat) (hj : j < T.N) : dig (T.C i) j ≤ 2047 := cut_le _ (by decide) hj
theorem bQ (i u : Nat) (hj : j < T.N) : dig (T.Q i u) j ≤ 31 := cut_le _ (by decide) hj
theorem bA (i u : Nat) (hj : j < T.N) : dig (T.A i u) j ≤ 127 := cut_le _ (by decide) hj
theorem bAlign (i w : Nat) (hj : j < T.N) : dig (T.align i w) j ≤ 127 := cut_le _ (by decide) hj

theorem valid (h : T.empty x = true) (hj : j < T.N) : ¬flag x j := clear (beq_iff_eq.mp h) hj

private theorem factor (h : x ≤ 460) (h' : y ≤ 2047) : y*(x+1) ≤ 2047*461 :=
  Nat.mul_le_mul h' (by omega)

theorem coords (ok : T.Checked) (hs : x+y+z = T.R) :
    let j := x + y*(T.R+1)
    j < T.N ∧ dig (T.C 0) j = T.R+x ∧ dig (T.C 1) j = T.R+y ∧ dig (T.C 2) j = T.R+z := by
  let j := x + y*(T.R+1)
  have hj : j < T.N := by
    have := Nat.mul_le_mul_right (T.R+1) (show y ≤ T.R by omega)
    unfold j N
    rw [Nat.add_mul T.R 1, Nat.one_mul]
    omega
  have bo := ok.bounds
  have hr : T.R ≤ 460 := by omega
  have hh := ok.grid
  simp only [Table.grid, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨he,hz⟩,hb⟩,ha⟩ := hh
  have hx : dig (T.C 0) j ≤ 2*T.R := by
    have hp := valid hb hj
    rw [flag_ge (T.hC 0) (T.hK _) (fun l hl => by have := bC 0 hl; unfold H; omega)
      (fun _ _ => by unfold H; omega) hj] at hp
    omega
  have hl : T.R ≤ dig (T.C 0) j := by
    have hp := valid ha hj
    rw [flag_ge (T.hK _) ((T.hC 0).add (T.hK 1)) (fun _ _ => by unfold H; omega)
      (fun l hl => by have := bC 0 hl; unfold H; omega) hj] at hp
    omega
  have h1 := ((T.hC 0).add ((T.hC 1).mul (T.R+1))).get
    (by intro l hh; have := bC 0 hh; have := factor hr (bC 1 hh); unfold B; omega) hj
  have hj' : Has T.N (stairs T.N) (fun l => l) := pack_stairs T.N
  have h2 := (hj'.add (T.hK (T.R*(T.R+2)))).get
    (by intro l hh; have := Nat.mul_le_mul hr (show T.R+2 ≤ 462 by omega); unfold B; omega) hj
  rw [he, h2] at h1
  have hj0 : j + T.R * (T.R+2) = T.R+x+(T.R+y)*(T.R+1) := by
    unfold j
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_two]
    ac_rfl
  have heq : dig (T.C 1) j = T.R+y := by
    rcases Nat.lt_trichotomy (dig (T.C 1) j) (T.R+y) with h|h|h
    · have h0 := Nat.mul_le_mul_right (T.R+1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h0
      omega
    · exact h
    · have h0 := Nat.mul_le_mul_right (T.R+1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h0
      omega
  rw [heq] at h1
  have h3 := (((T.hC 0).add (T.hC 1)).add (T.hC 2)).get (by
    intro l hh; have := bC 0 hh; have := bC 1 hh; have := bC 2 hh; unfold B; omega) hj
  rw [hz, (T.hK _).get (fun _ _ => by unfold B; omega) hj] at h3
  have h4 : dig (T.C 0) j = T.R+x := by omega
  have h5 : dig (T.C 2) j = T.R+z := by omega
  exact ⟨hj, h4, heq, h5⟩

def index (T : Table) (i c e : Nat) : Nat :=
  if i = 0 then c+e*(T.R+1)
  else if i = 1 then T.R-(c+e)+c*(T.R+1)
  else e+(T.R-(c+e))*(T.R+1)

theorem location (ok : T.Checked) (hi : i < 3) (he : c+e ≤ T.R) :
    let j := T.index i c e
    j < T.N ∧ dig (T.C i) j = T.R+c ∧ dig (T.C (next i)) j = T.R+e := by
  let z := T.R-(c+e)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · obtain ⟨h,a,b,_⟩ := coords ok (show c+e+z = T.R by unfold z; omega)
    exact ⟨h,a,b⟩
  · obtain ⟨h,_,a,b⟩ := coords ok (show z+c+e = T.R by unfold z; omega)
    exact ⟨h,a,b⟩
  · obtain ⟨h,b,_,a⟩ := coords ok (show e+z+c = T.R by unfold z; omega)
    exact ⟨h,a,b⟩

theorem next_lt (hi : i < 3) : next i < 3 := by unfold next; split <;> omega

theorem shifted (ok : T.Checked) (hi : i < 3) (hw : w ≤ T.U) (he : c+e+f = T.d+w) :
    dig (T.align i w) (T.index i c e) = dig (T.A (next i) w) (T.index (next i) e f) := by
  have hr : T.R = T.d + T.U := rfl
  have hj := (location ok hi (show c+e ≤ T.R by omega)).1
  have hj' := (location ok (next_lt hi) (show e+f ≤ T.R by omega)).1
  have hz : T.R - (c+e) = f + (T.U-w) := by omega
  have hz' : T.R - (e+f) = c + (T.U-w) := by omega
  simp only [align, A, cut, dig_and, (Has.const T.N 127).get (fun _ _ => by decide) hj,
    (Has.const T.N 127).get (fun _ _ => by decide) hj']
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · simp only [next, index, ite_true, ite_false, Nat.reduceEqDiff, dig_right, hz']
    congr 2
    ac_rfl
  · simp only [next, index, ite_true, ite_false, Nat.reduceEqDiff, dig_right, hz, hz']
    congr 2
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; ac_rfl
  · have eq : T.index 2 c e = T.index (next 2) e f + (T.R+1)*(T.U-w) := by
      simp only [next, index, ite_true, ite_false, Nat.reduceEqDiff, hz]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] <;> ac_rfl
    simp only [ite_false, Nat.reduceEqDiff, eq, dig_left]

theorem getRow (ok : T.Checked) (hi : i < 3) (hw : 1 ≤ w) (hu : w ≤ T.U) :
    T.entry i w = true ∧ ∀ u ≤ T.U, T.step i w u = true := by
  have h := ok.rows i hi (w-1) (by omega)
  rw [Nat.sub_add_cancel hw, row, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, fun _ h' => h.2 _ (List.mem_range.mpr (by omega))⟩

theorem cost_bound (ok : T.Checked) (hi : i < 3) (hw : 1 ≤ w) (hu : w ≤ T.U)
    (hj : j < T.N) : dig (T.A i w) j ≤ T.M := by
  have hb := ok.bounds
  have h := (getRow ok hi hw hu).1
  rw [entry, Bool.and_eq_true] at h
  have h' := valid h.1 hj
  rw [flag_ge (T.hA i w) (T.hK _) (by intro l hl; have := bA i w hl; unfold H; omega)
    (fun _ _ => by unfold H; omega) hj] at h'
  omega

theorem hint_le (ok : T.Checked) (hi : i < 3) (hw : 1 ≤ w) (hu : w ≤ T.U)
    (hj : j < T.N) (hc : dig (T.C i) j = T.R+c) (hp : 0 < c) (hs : c ≤ s*w) :
    dig (T.Q i w) j ≤ s := by
  have hb := ok.bounds
  have h := (getRow ok hi hw hu).1
  rw [entry, Bool.and_eq_true] at h
  have h' := valid h.2 hj
  rw [flag_and, flag_ge (T.hC i) (T.hK _) (by intro l hl; have := bC i hl; unfold H; omega)
    (fun _ _ => by unfold H; omega) hj,
    flag_ge (((T.hQ i w).mul w).add (T.hK _)) ((T.hC i).add (T.hK _)) (by
      intro l hl
      have := Nat.mul_le_mul (bQ i w hl) (show w ≤ 60 by omega)
      unfold H; omega) (by intro l hl; have := bC i hl; unfold H; omega) hj] at h'
  apply Nat.le_of_not_gt; intro hn
  have hm := Nat.mul_le_mul_right w (show s+1 ≤ dig (T.Q i w) j by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

theorem target_flag (ok : T.Checked) (hi : i < 3) (hu : w ≤ T.U)
    (hc : 0 < c) (he : 0 < e) (hce : c+e < T.d+w) (hw : e ≤ T.k*w) :
    flag (T.target i w) (T.index i c e) := by
  have hb := ok.bounds
  have hk := Nat.mul_le_mul (show T.k ≤ 25 by omega) (show w ≤ 60 by omega)
  obtain ⟨hj,hx,hy⟩ := location ok hi (show c+e ≤ T.R by unfold R; omega)
  unfold target
  rw [flag_and, flag_and, flag_and,
    flag_ge (T.hC i) (T.hK _) (by intro l hl; have := bC i hl; unfold H; omega)
      (fun _ _ => by unfold H; omega) hj,
    flag_ge (T.hC (next i)) (T.hK _) (by intro l hl; have := bC (next i) hl; unfold H; omega)
      (fun _ _ => by unfold H; omega) hj,
    flag_ge (T.hK _) (T.hC (next i)) (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC (next i) hl; unfold H; omega) hj,
    flag_ge (T.hK _) ((T.hS i).add (T.hK 1)) (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC i hl; have := bC (next i) hl; unfold H; omega) hj]
  omega

theorem source_flag (ok : T.Checked) (hi : i < 3) (hu : u ≤ T.U)
    (hce : c+e < T.d+u) (hs : c ≤ T.k*u) : flag (T.source i u) (T.index i c e) := by
  have hb := ok.bounds
  have hk := Nat.mul_le_mul (show T.k ≤ 25 by omega) (show u ≤ 60 by omega)
  obtain ⟨hj,hx,hy⟩ := location ok hi (show c+e ≤ T.R by unfold R; omega)
  unfold source
  rw [flag_and,
    flag_ge (T.hK _) (T.hC i) (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC i hl; unfold H; omega) hj,
    flag_ge (T.hK _) ((T.hS i).add (T.hK 1)) (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC i hl; have := bC (next i) hl; unfold H; omega) hj]
  omega

theorem pair_flag (ok : T.Checked) (hi : i < 3) (hu : 1 ≤ u) (hu' : u ≤ T.U)
    (hw : 1 ≤ w) (hw' : w ≤ T.U) (hc : 0 < c) (he : 0 < e) (hce : c+e ≤ T.R)
    (hs : c ≤ s*u) (hv : e ≤ v*w)
    (hp : c+e+s*(w-u)+v*(u-w) ≤ T.k * max u w) :
    flag (T.pair i u w) (T.index i c e) := by
  have hb := ok.bounds
  have hk := Nat.mul_le_mul (show T.k ≤ 25 by omega) (show max u w ≤ 60 by omega)
  obtain ⟨hj,hx,hy⟩ := location ok hi hce
  have hq := Nat.mul_le_mul_right (w-u) (hint_le ok hi hu hu' hj hx hc hs)
  have hq' := Nat.mul_le_mul_right (u-w) (hint_le ok (next_lt hi) hw hw' hj hy he hv)
  unfold pair
  rw [flag_ge (T.hK _) (((T.hS i).add ((T.hQ i u).mul (w-u))).add
      ((T.hQ (next i) w).mul (u-w))) (fun _ _ => by unfold H; omega) (by
        intro l hl
        have := bC i hl
        have := bC (next i) hl
        have := Nat.mul_le_mul (bQ i u hl) (show w-u ≤ 60 by omega)
        have := Nat.mul_le_mul (bQ (next i) w hl) (show u-w ≤ 60 by omega)
        unfold H; omega) hj]
  omega

/-- State at the end of a triple. Large excess pays for the whole previous deficit. -/
def debt (T : Table) (i c e u : Nat) :=
  if 1 ≤ u ∧ u ≤ T.U then dig (T.A i u) (T.index i c e) else 0

theorem debt_bound (ok : T.Checked) (hi : i < 3) (hc : c+e < T.d+u) :
    T.debt i c e u ≤ T.M := by
  unfold debt
  split
  · rename_i h
    exact cost_bound ok hi h.1 h.2 (location ok hi (show c+e ≤ T.R by unfold R; omega)).1
  · omega

theorem initial (ok : T.Checked) (hi : i < 3) (hw : 1 ≤ w)
    (hc : 0 < c) (he : 0 < e) (hf : 0 < f) (ht : c+e+f = T.d+w)
    (hv : e ≤ T.k*w) : T.h ≤ T.debt (next i) e f w + 2*w := by
  have hb := ok.bounds
  by_cases hw' : w ≤ T.U
  · have hj := (location ok hi (show c+e ≤ T.R by unfold R; omega)).1
    have hg := target_flag ok hi hw' hc he (by omega) hv
    have hr := (getRow ok hi hw hw').2 0 (Nat.zero_le _)
    rw [step, ite_eq_left rfl] at hr
    have h := valid hr hj
    rw [flag_and, flag_ge (T.hK _) ((T.hAlign i w).add (T.hK _))
      (fun _ _ => by unfold H; omega) (by intro l hl; have := bAlign i w hl; unfold H; omega)
      hj, shifted ok hi hw' ht] at h
    rw [debt, ite_eq_left ⟨hw,hw'⟩]
    apply Nat.le_of_not_gt; intro hn
    exact h ⟨hg, by omega⟩
  · omega

theorem transition (ok : T.Checked) (hi : i < 3) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (hc : 0 < c) (he : 0 < e) (hf : 0 < f)
    (huv : c+e < T.d+u) (ht : c+e+f = T.d+w)
    (hs : c ≤ s*u) (hs' : s ≤ T.k) (hv : e ≤ v*w) (hv' : v ≤ T.k)
    (hp : c+e+s*(w-u)+v*(u-w) ≤ T.k * max u w) :
    T.debt i c e u + T.h ≤ T.debt (next i) e f w + 2*w := by
  have hb := ok.bounds
  have hvk := Nat.le_trans hv (Nat.mul_le_mul_right _ hv')
  by_cases hu' : u ≤ T.U
  · by_cases hw' : w ≤ T.U
    · have hce : c+e ≤ T.R := by unfold R; omega
      have hj := (location ok hi hce).1
      have hg := target_flag ok hi hw' hc he (by omega) hvk
      have hs0 := source_flag ok hi hu' huv (Nat.le_trans hs (Nat.mul_le_mul_right _ hs'))
      have hp0 := pair_flag ok hi hu hu' hw hw' hc he hce hs hv hp
      have hr := (getRow ok hi hw hw').2 u hu'
      rw [step, ite_eq_right (by omega)] at hr
      have h := valid hr hj
      rw [flag_and, flag_and, flag_and,
          flag_ge ((T.hA i u).add (T.hK _)) ((T.hAlign i w).add (T.hK _))
          (by intro l hl; have := bA i u hl; unfold H; omega)
          (by intro l hl; have := bAlign i w hl; unfold H; omega)
          hj, shifted ok hi hw' ht] at h
      rw [debt, ite_eq_left ⟨hu,hu'⟩, debt, ite_eq_left ⟨hw,hw'⟩]
      apply Nat.le_of_not_gt; intro hn
      exact h ⟨⟨⟨hg,hs0⟩,hp0⟩, by omega⟩
    · have hm := debt_bound ok hi huv
      unfold M at hm
      omega
  · rw [debt, ite_eq_right (by omega), Nat.zero_add]
    exact initial ok hi hw hc he hf ht hvk

end E612.Odd.Table
