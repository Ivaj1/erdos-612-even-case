import Odd.Credit

/-! Grid decoding adapted from Odd.DirectCheck. The three rotations
turn the horizontal, vertical and cyclic moves into constant shifts. -/
namespace E612.Odd.Table.Credit
open Words
variable {T : Table} {K b i j u w x y z c e f n a : Nat}

theorem Checked.bounds (ok : Checked T K b) :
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

theorem coords (ok : Checked T K b) (hs : x+y+z = T.R) :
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

theorem location (ok : Checked T K b) (hi : i < 3) (he : c+e ≤ T.R) :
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

theorem target_flag (ok : Checked T K b) (hi : i < 3) (hu : w ≤ T.U)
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

def height (T : Table) (i c e : ℕ) := dig (ht T i) (T.index i c e)
def addend (T : Table) (i c e u : ℕ) := dig (adj T i u) (T.index i c e)

theorem hx (i n a : ℕ) : Has T.N (stepX T i n a) (dig (stepX T i n a)) :=
  has_cut _ _ (by decide)
theorem hy (i a : ℕ) : Has T.N (stepY T i a) (dig (stepY T i a)) :=
  has_cut _ _ (by decide)
theorem hh (i : ℕ) : Has T.N (ht T i) (dig (ht T i)) := has_cut _ _ (by decide)
theorem ha (i u : ℕ) : Has T.N (adj T i u) (dig (adj T i u)) := has_cut _ _ (by decide)

theorem bx (i n a : ℕ) (hj : j < T.N) : dig (stepX T i n a) j ≤ 65535 := cut_le _ (by decide) hj
theorem by' (i a : ℕ) (hj : j < T.N) : dig (stepY T i a) j ≤ 65535 := cut_le _ (by decide) hj
theorem bh (i : ℕ) (hj : j < T.N) : dig (ht T i) j ≤ 65535 := cut_le _ (by decide) hj
theorem ba (i u : ℕ) (hj : j < T.N) : dig (adj T i u) j ≤ 255 := cut_le _ (by decide) hj

theorem rotate (hi : i < 3) (he : c+e+f = T.R) :
    T.index i c e = T.index (next i) e f := by
  have h : T.R-(c+e) = f := by omega
  have h' : T.R-(e+f) = c := by omega
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp [index, next,h,h']

theorem horizontal (ok : Checked T K b) (hi : i < 3) (hc : c+n+e ≤ T.R) (a : ℕ) :
    dig (stepX T i n a) (T.index i c e) =
      dig a (T.index i (c+n) e) &&& 65535 := by
  have hj := (location ok hi (show c+e ≤ T.R by omega)).1
  have hz : T.R-(c+e) = T.R-(c+n+e)+n := by omega
  rw [stepX, cut, dig_and, (Has.const T.N 65535).get (fun _ _ => by decide) hj]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · simp only [ite_true, dig_right, index]
    congr 2
    omega
  · simp only [ite_false, Nat.reduceEqDiff, ite_true, dig_right, index, hz]
    congr 2
    ring
  · have h : T.index 2 c e = T.index 2 (c+n) e + (T.R+1)*n := by
      simp only [index, ite_false, Nat.reduceEqDiff, hz]
      ring
    simp only [ite_false, Nat.reduceEqDiff, h, dig_left]

theorem vertical (ok : Checked T K b) (hi : i < 3) (hc : c+e+1 ≤ T.R) :
    dig (stepY T i (ht T i)) (T.index i c e) = height T i c (e+1) := by
  have hj := (location ok hi (show c+e ≤ T.R by omega)).1
  have hj' := (location ok hi (show c+(e+1) ≤ T.R by omega)).1
  have hz : T.R-(c+e) = T.R-(c+(e+1))+1 := by omega
  rw [stepY, cut, dig_and, (Has.const T.N 65535).get (fun _ _ => by decide) hj]
  suffices h : dig (if i = 0 then ht T i >>> (24*(T.R+1)) else
      if i = 1 then ht T i <<< (24*1) else ht T i <<< (24*T.R)) (T.index i c e) =
        dig (ht T i) (T.index i c (e+1)) by
    rw [h, height, ht, cut, dig_and, (Has.const T.N 65535).get (fun _ _ => by decide) hj',
      Nat.and_assoc, Nat.and_self]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · simp only [ite_true, dig_right, index]
    congr 1
    ring
  · have h : T.index 1 c e = T.index 1 c (e+1) + 1 := by
      simp only [index, ite_false, ite_true, Nat.reduceEqDiff, hz]
      omega
    simp only [ite_false, ite_true, Nat.reduceEqDiff, h, dig_left]
  · have h : T.index 2 c e = T.index 2 c (e+1) + T.R := by
      simp only [index, ite_false, Nat.reduceEqDiff, hz]
      ring
    simp only [ite_false, Nat.reduceEqDiff, h, dig_left]

theorem trimH (i : ℕ) (hj : j < T.N) : dig (ht T i) j &&& 65535 = dig (ht T i) j := by
  rw [ht, cut, dig_and, (Has.const T.N 65535).get (fun _ _ => by decide) hj,
    Nat.and_assoc, Nat.and_self]

theorem trimA (i u : ℕ) (hj : j < T.N) : dig (adj T i u) j &&& 65535 = dig (adj T i u) j := by
  rw [adj, cut, dig_and, (Has.const T.N 255).get (fun _ _ => by decide) hj,
    Nat.and_assoc, show 255 &&& 65535 = 255 by decide]

end E612.Odd.Table.Credit
