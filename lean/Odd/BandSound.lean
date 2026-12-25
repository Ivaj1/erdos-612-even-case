import Odd.Band

/-! Specialization of Odd.DilateSound to the gated rows. The grid and lane inequalities are unchanged. Only the shift matching the actual transition must pass the gate. -/
namespace E612.Odd.Table.Band
open Words
open Dilate (shift upper lower count start)
variable {T : Table} {lo hiR : ℕ} {i j u w x y z c e f s v : Nat}

theorem Checked.bounds (ok : Checked T lo hiR) :
    T.d ≤ 640 ∧ T.U ≤ 60 ∧ T.k ≤ 100 ∧ T.h ≤ 42 ∧
    T.h ≤ 2*(T.U+1) ∧ T.M + 2 ≤ 2*T.d ∧ T.R ≤ 700 ∧ T.N ≤ 491401 ∧ T.M ≤ 122 := by
  have h := ok.size
  simp only [Four.shape, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr : T.R ≤ 700 := by unfold R; omega
  have hn := Nat.mul_le_mul (show T.R + 1 ≤ 701 by omega) (show T.R + 1 ≤ 701 by omega)
  unfold N M
  unfold M at h
  omega

private theorem factor (h : x ≤ 700) (h' : y ≤ 2047) : y*(x+1) ≤ 2047*701 :=
  Nat.mul_le_mul h' (by omega)

theorem coords (ok : Checked T lo hiR) (hs : x+y+z = T.R) :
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

theorem location (ok : Checked T lo hiR) (hi : i < 3) (he : c+e ≤ T.R) :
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

theorem shifted (ok : Checked T lo hiR) (hi : i < 3) (hv : v ≤ T.R) (he : c+e+f = v)
    (w : ℕ) :
    dig (shift T i w v) (T.index i c e) = dig (T.A (next i) w) (T.index (next i) e f) := by
  have hr : T.R = T.d + T.U := rfl
  have hj := (location ok hi (show c+e ≤ T.R by omega)).1
  have hj' := (location ok (next_lt hi) (show e+f ≤ T.R by omega)).1
  have hz : T.R - (c+e) = f + (T.R-v) := by omega
  have hz' : T.R - (e+f) = c + (T.R-v) := by omega
  simp only [shift, A, cut, dig_and, (Has.const T.N 127).get (fun _ _ => by decide) hj,
    (Has.const T.N 127).get (fun _ _ => by decide) hj']
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · simp only [next, index, ite_true, ite_false, Nat.reduceEqDiff, dig_right, hz']
    congr 2
    ac_rfl
  · simp only [next, index, ite_true, ite_false, Nat.reduceEqDiff, dig_right, hz, hz']
    congr 2
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; ac_rfl
  · have eq : T.index 2 c e = T.index (next 2) e f + (T.R+1)*(T.R-v) := by
      simp only [next, index, ite_true, ite_false, Nat.reduceEqDiff, hz]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
    simp only [ite_false, Nat.reduceEqDiff, eq, dig_left]

theorem getRow (ok : Checked T lo hiR) (hi : i < 3) (hw : 1 ≤ w) (hu : w ≤ T.U) :
    (T.empty (ge T.N (T.A i w) (T.const (T.M+1))) = true ∧
      ∀ a ∈ List.range T.U, upper T i w a = true) ∧
      ∀ l ∈ List.range (count T w), (!allow lo hiR (T.k/2) (T.h/2) w (start T w+l) || lower T i w l) = true := by
  have h := ok.rows i hi (w-1) (by omega)
  simpa only [Nat.sub_add_cancel hw, row, Bool.and_eq_true, List.all_eq_true] using h

theorem debt_bound (ok : Checked T lo hiR) (hi : i < 3) (c e u : ℕ) :
    T.debt i c e u ≤ T.M ∨ T.R < c+e := by
  by_cases h : c+e ≤ T.R
  · left
    unfold debt
    split
    · rename_i hp
      have hb := ok.bounds
      have hj := (location ok hi h).1
      have h' := valid (getRow ok hi hp.1 hp.2).1.1 hj
      rw [flag_ge (T.hA i u) (T.hK _) (by intro l hl; have := bA i u hl; unfold H; omega)
        (fun _ _ => by unfold H; omega) hj] at h'
      omega
    · omega
  · exact .inr (by omega)

theorem upper_bound (ok : Checked T lo hiR) (hi : i < 3) (hw : 1 ≤ w) (hw' : w ≤ T.U)
    (hce : c+e ≤ T.R) (hp : c*w+e*u < T.k*u*w+max u w) :
    T.debt i c e u ≤ dig (Four.Q T i w) (T.index i c e) := by
  unfold debt
  split
  case isFalse => omega
  rename_i hu
  obtain ⟨hj,hx,hy⟩ := location ok hi hce
  have h := (getRow ok hi hw hw').1.2 (u-1) (List.mem_range.mpr (by omega))
  rw [upper, Nat.sub_add_cancel hu.1] at h
  have z := valid h hj
  have hb := ok.bounds
  have b₁ := Nat.mul_le_mul (show T.R ≤ 700 by omega) (show w ≤ 60 by omega)
  have b₂ := Nat.mul_le_mul (show T.R ≤ 700 by omega) (show u ≤ 60 by omega)
  have b₃ := Nat.mul_le_mul (Nat.mul_le_mul (show T.k ≤ 100 by omega)
    (show u ≤ 60 by omega)) (show w ≤ 60 by omega)
  rw [flag_and,Dilate.pair,
    flag_ge (T.hK _) ((((T.hC i).mul w).add ((T.hC (next i)).mul u)).add (T.hK _))
      (fun _ _ => by unfold H; omega)
      (by intro l hl
          have := Nat.mul_le_mul (bC i hl) (show w ≤ 60 by omega)
          have := Nat.mul_le_mul (bC (next i) hl) (show u ≤ 60 by omega)
          unfold H; omega) hj,
    flag_ge (T.hA i u) ((Four.hQ T i w).add (T.hK _))
      (by intro l hl; have := bA i u hl; unfold H; omega)
      (by intro l hl; have := Four.bQ i w hl; unfold H; omega) hj] at z
  rw [hx,hy,Nat.add_mul,Nat.add_mul T.R e] at z
  omega

set_option maxHeartbeats 1000000 in
theorem transition (ok : Checked T lo hiR) (hi : i < 3) (hw : 1 ≤ w)
    (hc : 0 < c) (he : 0 < e)
    (hv : w ≤ T.U → v ≤ T.R)
    (hs : start T w ≤ v) (hs' : v < start T w + count T w)
    (ha : allow lo hiR (T.k/2) (T.h/2) w v = true)
    (hce : c+e < v) (ht : c+e+f = v) (hy : e ≤ T.k*w)
    (hp : c*w+e*u < T.k*u*w+max u w) :
    min T.M (T.debt i c e u) + T.h ≤ min T.M (T.debt (next i) e f w) + 2*w := by
  have hb := ok.bounds
  by_cases hw' : w ≤ T.U
  case neg =>
    unfold M
    omega
  have hvr := hv hw'
  have le : c+e ≤ T.R := by omega
  have up := upper_bound ok hi hw hw' le hp
  obtain ⟨hj,hx,hz⟩ := location ok hi le
  have h := (getRow ok hi hw hw').2 (v-start T w) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hs,ha] at h
  simp only [Bool.not_true,Bool.false_or] at h
  simp only [lower,Nat.add_sub_of_le hs] at h
  have z := valid h hj
  have hq := Nat.mul_le_mul (show T.k ≤ 100 by omega) (show w ≤ 60 by omega)
  have hl : Has T.N (shift T i w v) (dig (shift T i w v)) := has_cut _ _ (by decide)
  rw [flag_and, flag_and, flag_and, flag_and,
    flag_ge (T.hC i) (T.hK _) (by intro l ht; have := bC i ht; unfold H; omega)
      (fun _ _ => by unfold H; omega) hj,
    flag_ge (T.hC (next i)) (T.hK _) (by intro l ht; have := bC (next i) ht; unfold H; omega)
      (fun _ _ => by unfold H; omega) hj,
    flag_ge (T.hK _) (T.hC (next i)) (fun _ _ => by unfold H; omega)
      (by intro l ht; have := bC (next i) ht; unfold H; omega) hj,
    flag_ge (T.hK _) ((T.hS i).add (T.hK 1)) (fun _ _ => by unfold H; omega)
      (by intro l ht; have := bC i ht; have := bC (next i) ht; unfold H; omega) hj,
    flag_ge ((Four.hQ T i w).add (T.hK _)) (hl.add (T.hK _))
      (by intro l ht; have := Four.bQ i w ht; unfold H; omega)
      (by intro l ht
          have b : dig (shift T i w v) l ≤ 127 := cut_le _ (by decide) ht
          unfold H; omega) hj,
    hx,hz,shifted ok hi hvr ht w] at z
  have et : T.debt (next i) e f w = dig (T.A (next i) w) (T.index (next i) e f) := ite_eq_left ⟨hw,hw'⟩
  have b := (debt_bound ok (next_lt hi) e f w).resolve_right (by omega)
  rw [min_eq_right b,et]
  omega

end E612.Odd.Table.Band
