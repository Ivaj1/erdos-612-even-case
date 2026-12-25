import Odd.Small

/-! The same packed soundness and counting argument as Odd.Sound,
Odd.Bound and Odd.Small with 7-bit clique hints to handle up to 100 classes.
This isolates the new direct tables from the previously checked data. -/
namespace E612.Odd.Table.Four
open Words Finset
open E612.Table (excess joint)
variable {T : Table} {i j u w x y z c e f s v d k : Nat}

section
variable (T : Table)
def Q (i u : Nat) := cut T.N 127 (T.hint i u)
theorem hQ (i u : Nat) : Has T.N (Q T i u) (dig (Q T i u)) := has_cut _ _ (by decide)

def entry (i u : Nat) : Bool :=
  T.empty (ge T.N (T.A i u) (T.const (T.M+1))) &&
  T.empty (ge T.N (T.C i) (T.const (T.R+1)) &&&
    ge T.N (Q T i u * u + T.const T.R) (T.C i + T.const u))

def pair (i u w : Nat) : Nat :=
  ge T.N (T.const (2*T.R + T.k * max u w))
    (T.S i + Q T i u * (w-u) + Q T (next i) w * (u-w))

/-- Look for a violation of the telescoping inequality among all admissible pairs. -/
def step (i w u : Nat) : Bool :=
  if u = 0 then
    T.empty (T.target i w &&& ge T.N (T.const T.h) (T.align i w + T.const (2*w+1)))
  else
    T.empty (T.target i w &&& T.source i u &&& pair T i u w &&&
      ge T.N (T.A i u + T.const T.h) (T.align i w + T.const (2*w+1)))

def row (i w : Nat) : Bool :=
  entry T i w && (List.range (T.U+1)).all (step T i w)

end
theorem bQ (i u : Nat) (hj : j < T.N) : dig (Q T i u) j ≤ 127 := cut_le _ (by decide) hj

def shape (T : Table) : Bool :=
  T.d ≤ 640 && T.U ≤ 60 && T.k ≤ 100 && T.h ≤ 42 &&
  T.h ≤ 2 * (T.U+1) && T.M + 2 ≤ 2 * T.d

structure Checked (T : Table) : Prop where
  size : shape T = true
  grid : T.grid = true
  rows : ∀ i < 3, ∀ w < T.U, row T i (w+1) = true

theorem Checked.bounds (ok : Checked T) :
    T.d ≤ 640 ∧ T.U ≤ 60 ∧ T.k ≤ 100 ∧ T.h ≤ 42 ∧
    T.h ≤ 2*(T.U+1) ∧ T.M + 2 ≤ 2*T.d ∧ T.R ≤ 700 ∧ T.N ≤ 491401 ∧ T.M ≤ 122 := by
  have h := ok.size
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr : T.R ≤ 700 := by unfold R; omega
  have hn := Nat.mul_le_mul (show T.R + 1 ≤ 701 by omega) (show T.R + 1 ≤ 701 by omega)
  unfold N M
  unfold M at h
  omega

private theorem factor (h : x ≤ 700) (h' : y ≤ 2047) : y*(x+1) ≤ 2047*701 :=
  Nat.mul_le_mul h' (by omega)

theorem coords (ok : Checked T) (hs : x+y+z = T.R) :
    let j := x + y*(T.R+1)
    j < T.N ∧ dig (T.C 0) j = T.R+x ∧ dig (T.C 1) j = T.R+y ∧ dig (T.C 2) j = T.R+z := by
  let j := x + y*(T.R+1)
  have hj : j < T.N := by
    have := Nat.mul_le_mul_right (T.R+1) (show y ≤ T.R by omega)
    unfold j N
    rw [Nat.add_mul T.R 1, Nat.one_mul]
    omega
  have bo := ok.bounds
  have hr : T.R ≤ 700 := by omega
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
    (by intro l hh; have := Nat.mul_le_mul hr (show T.R+2 ≤ 702 by omega); unfold B; omega) hj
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

theorem location (ok : Checked T) (hi : i < 3) (he : c+e ≤ T.R) :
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

theorem shifted (ok : Checked T) (hi : i < 3) (hw : w ≤ T.U) (he : c+e+f = T.d+w) :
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
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
    simp only [ite_false, Nat.reduceEqDiff, eq, dig_left]

theorem getRow (ok : Checked T) (hi : i < 3) (hw : 1 ≤ w) (hu : w ≤ T.U) :
    entry T i w = true ∧ ∀ u ≤ T.U, step T i w u = true := by
  have h := ok.rows i hi (w-1) (by omega)
  rw [Nat.sub_add_cancel hw, row, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, fun _ h' => h.2 _ (List.mem_range.mpr (by omega))⟩

theorem cost_bound (ok : Checked T) (hi : i < 3) (hw : 1 ≤ w) (hu : w ≤ T.U)
    (hj : j < T.N) : dig (T.A i w) j ≤ T.M := by
  have hb := ok.bounds
  have h := (getRow ok hi hw hu).1
  rw [entry, Bool.and_eq_true] at h
  have h' := valid h.1 hj
  rw [flag_ge (T.hA i w) (T.hK _) (by intro l hl; have := bA i w hl; unfold H; omega)
    (fun _ _ => by unfold H; omega) hj] at h'
  omega

theorem hint_le (ok : Checked T) (hi : i < 3) (hw : 1 ≤ w) (hu : w ≤ T.U)
    (hj : j < T.N) (hc : dig (T.C i) j = T.R+c) (hp : 0 < c) (hs : c ≤ s*w) :
    dig (Q T i w) j ≤ s := by
  have hb := ok.bounds
  have h := (getRow ok hi hw hu).1
  rw [entry, Bool.and_eq_true] at h
  have h' := valid h.2 hj
  rw [flag_and, flag_ge (T.hC i) (T.hK _) (by intro l hl; have := bC i hl; unfold H; omega)
    (fun _ _ => by unfold H; omega) hj,
    flag_ge (((hQ T i w).mul w).add (T.hK _)) ((T.hC i).add (T.hK _)) (by
      intro l hl
      have := Nat.mul_le_mul (bQ i w hl) (show w ≤ 60 by omega)
      unfold H; omega) (by intro l hl; have := bC i hl; unfold H; omega) hj] at h'
  apply Nat.le_of_not_gt; intro hn
  have hm := Nat.mul_le_mul_right w (show s+1 ≤ dig (Q T i w) j by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

theorem target_flag (ok : Checked T) (hi : i < 3) (hu : w ≤ T.U)
    (hc : 0 < c) (he : 0 < e) (hce : c+e < T.d+w) (hw : e ≤ T.k*w) :
    flag (T.target i w) (T.index i c e) := by
  have hb := ok.bounds
  have hk := Nat.mul_le_mul (show T.k ≤ 100 by omega) (show w ≤ 60 by omega)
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

theorem source_flag (ok : Checked T) (hi : i < 3) (hu : u ≤ T.U)
    (hce : c+e < T.d+u) (hs : c ≤ T.k*u) : flag (T.source i u) (T.index i c e) := by
  have hb := ok.bounds
  have hk := Nat.mul_le_mul (show T.k ≤ 100 by omega) (show u ≤ 60 by omega)
  obtain ⟨hj,hx,hy⟩ := location ok hi (show c+e ≤ T.R by unfold R; omega)
  unfold source
  rw [flag_and,
    flag_ge (T.hK _) (T.hC i) (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC i hl; unfold H; omega) hj,
    flag_ge (T.hK _) ((T.hS i).add (T.hK 1)) (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC i hl; have := bC (next i) hl; unfold H; omega) hj]
  omega

theorem pair_flag (ok : Checked T) (hi : i < 3) (hu : 1 ≤ u) (hu' : u ≤ T.U)
    (hw : 1 ≤ w) (hw' : w ≤ T.U) (hc : 0 < c) (he : 0 < e) (hce : c+e ≤ T.R)
    (hs : c ≤ s*u) (hv : e ≤ v*w)
    (hp : c+e+s*(w-u)+v*(u-w) ≤ T.k * max u w) :
    flag (pair T i u w) (T.index i c e) := by
  have hb := ok.bounds
  have hk := Nat.mul_le_mul (show T.k ≤ 100 by omega) (show max u w ≤ 60 by omega)
  obtain ⟨hj,hx,hy⟩ := location ok hi hce
  have hq := Nat.mul_le_mul_right (w-u) (hint_le ok hi hu hu' hj hx hc hs)
  have hq' := Nat.mul_le_mul_right (u-w) (hint_le ok (next_lt hi) hw hw' hj hy he hv)
  unfold pair
  rw [flag_ge (T.hK _) (((T.hS i).add ((hQ T i u).mul (w-u))).add
      ((hQ T (next i) w).mul (u-w))) (fun _ _ => by unfold H; omega) (by
        intro l hl
        have := bC i hl
        have := bC (next i) hl
        have := Nat.mul_le_mul (bQ i u hl) (show w-u ≤ 60 by omega)
        have := Nat.mul_le_mul (bQ (next i) w hl) (show u-w ≤ 60 by omega)
        unfold H; omega) hj]
  omega

theorem debt_bound (ok : Checked T) (hi : i < 3) (hc : c+e < T.d+u) :
    T.debt i c e u ≤ T.M := by
  unfold debt
  split
  · rename_i h
    exact cost_bound ok hi h.1 h.2 (location ok hi (show c+e ≤ T.R by unfold R; omega)).1
  · omega

theorem initial (ok : Checked T) (hi : i < 3) (hw : 1 ≤ w)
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

theorem transition (ok : Checked T) (hi : i < 3) (hu : 1 ≤ u) (hw : 1 ≤ w)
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

private def phase : ℕ → ℕ
  | 0 => next 0
  | i+1 => next (phase i)

private theorem phase_lt (i : ℕ) : phase i < 3 := by
  induction i with
  | zero => decide
  | succ i ih => exact next_lt ih

theorem sequence (ok : Checked T) {p : ℕ} (hp : 2 ≤ p) (hbal : 2*T.d+T.h = 3*p)
    (n s : ℕ → ℕ) (D : ℕ) (hfirst : T.d ≤ n 1)
    (hl : ∀ i ≤ D, 1 ≤ s i ∧ s i ≤ T.k ∧ s i ≤ n i)
    (hS : ∀ j, condS T.d (n j) (n (j+1)) (n (j+2)) (s (j+1)))
    (hP : ∀ j, condP T.k T.d (n j) (n (j+1)) (n (j+2)) (n (j+3)) (s (j+1)) (s (j+2))) :
    p * (D+1) + 4 ≤ 2 * (∑ i ∈ range (D+1), n i) + 2*p := by
  have hn : ∀ i ≤ D, 1 ≤ n i := fun i hi => (hl i hi).1.trans (hl i hi).2.2
  cases D with
  | zero => simp; have := hn 0 le_rfl; omega
  | succ L =>
    let sz := fun i => n i + n (i+1) + n (i+2)
    let u := fun i => sz i - T.d
    let a := fun i => T.debt (phase i) (n (i+1)) (n (i+2)) (u i)
    have hu : ∀ i < L, 1 ≤ u i ∧ sz i = T.d+u i ∧ n (i+1) ≤ s (i+1)*u i := by
      intro i hi
      exact excess (hl (i+1) (by omega)).1 (hn (i+1) (by omega)) (hS i)
    have pref : ∀ i < L, 3*p*(i+1) ≤ 2 * (∑ j ∈ range (i+1), sz j) + a i := by
      intro i
      induction i with
      | zero =>
        intro hi
        obtain ⟨hw,heq,hv⟩ := hu 0 hi
        have hinit : T.h ≤ a 0 + 2*u 0 :=
          initial ok (show 0 < 3 by decide) hw (hn 0 (by omega)) (hn 1 (by omega))
            (hn 2 (by omega)) heq (hv.trans (Nat.mul_le_mul_right _ (hl 1 (by omega)).2.1))
        rw [sum_range_succ, sum_range_zero, zero_add, Nat.mul_one]
        omega
      | succ i ih =>
        intro hi
        obtain ⟨hu0,heq0,hs0⟩ := hu i (by omega)
        obtain ⟨hu1,heq1,hs1⟩ := hu (i+1) hi
        have h0 := hl (i+1) (by omega)
        have h1 := hl (i+2) (by omega)
        have hpair := joint h0.1 h1.1 heq0 heq1 (hP i)
        have hce : n (i+1) + n (i+2) < T.d + u i := by
          have := hn i (by omega)
          unfold sz at heq0
          omega
        have ht : a i + T.h ≤ a (i+1) + 2*u (i+1) :=
          transition ok (phase_lt i) hu0 hu1 (hn (i+1) (by omega)) (hn (i+2) (by omega))
            (hn (i+3) (by omega)) hce heq1 hs0 h0.2.1 hs1 h1.2.1 hpair
        have := ih (by omega)
        rw [sum_range_succ _ (i+1), Nat.mul_succ _ (i+1)]
        omega
    have total : 3*p*L ≤ 2 * (∑ j ∈ range L, sz j) + T.M := by
      cases L with
      | zero => simp
      | succ i =>
        have hce : n (i+1) + n (i+2) < T.d + u i := by
          have := hn i (by omega)
          have heq := (hu i (by omega)).2.1
          unfold sz at heq
          omega
        have hfin : a i ≤ T.M := debt_bound ok (phase_lt i) hce
        exact (pref i (by omega)).trans (Nat.add_le_add le_rfl hfin)
    have ht := triple_sum n L
    have h0 := hn 0 (by omega)
    have hL := hn L (by omega)
    have hD := hn (L+1) (by omega)
    have hb := ok.bounds
    change 3*p*L ≤ 2 * (∑ i ∈ range L, (n i + n (i+1) + n (i+2))) + T.M at total
    rw [show L.succ + 1 = L+2 by omega, Nat.mul_add p L 2]
    rw [Nat.mul_assoc] at total
    omega

variable {r t : ℕ}
theorem via_table {T : Table} (hr : 2 ≤ r) (ht : 0 < t) (ok : Checked T)
    (hk : T.k = 2*r) (hd : T.d = t*(3*r-1)) (hh : T.h = 2*t) :
    Claim r (t*(3*r-1)) := by
  apply from_count hr ht
  intro V _ H _ hc hcl hδ
  rw [← hd] at hδ
  rw [← hk] at hcl
  obtain ⟨n,s,h₁,hn,hl,hS,hP⟩ := exists_layers_first H hc hcl
    (fun v => hδ ▸ H.minDegree_le_degree v)
  have hp : 2 ≤ 2*(r*t) := by have := Nat.mul_pos (by omega : 0 < r) ht; omega
  have eq : 2*T.d + T.h = 3*(2*(r*t)) := by
    rw [hd,hh]
    have e := congrArg (fun i => t*i) (Nat.sub_add_cancel (show 1 ≤ 3*r by omega))
    nlinarith
  have h := sequence ok hp eq n s H.diam h₁ hl hS hP
  rw [Nat.mul_succ, Nat.mul_assoc] at h
  omega

end E612.Odd.Table.Four
