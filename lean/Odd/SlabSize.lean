import Odd.SlabGeometry

/-! Three upper bounds at every nonzero price. -/
namespace E612.Odd.Cross.Strip.Slab.Board
open E612.Words
set_option maxHeartbeats 4000000
variable {T : Board} {a b i x z n co m : ℕ}

def delta (v : ℕ) := (v-131072)+(131072-v)

theorem limitAt {f : ℕ → ℕ} (h : limit n a (T.V n 0) m co = true)
    (u : Has n co f) (hm : m≤5740) (hf : ∀ j<n, f j≤16380)
    (ha : a≤205) (hi : i<n) (nz : dig (T.V n 0) i ≠ 131072) :
    16*delta (dig (T.V n 0) i) + f i*a ≤ m*a := by
  have bnd := Nat.mul_le_mul hm ha
  simp only [limit,Bool.and_eq_true] at h
  have low := erased h.1 hi
  have high := erased h.2 hi
  rw [flag_and,flag_ge (T.hV _ _) (flag_const _ _)
    (by intro j hj;have := T.bV 0 hj;unfold H;omega) (by intros;decide) hi,
    flag_ge (((T.hV _ _).mul 16).add (u.mul a)) (flag_const _ _)
      (by intro j hj;have := Nat.mul_le_mul (hf j hj) ha;have := T.bV 0 hj;unfold H;omega)
      (by intros;unfold H;omega) hi] at low
  rw [flag_and,flag_ge (flag_const _ _) (T.hV _ _) (by intros;decide)
    (by intro j hj;have := T.bV 0 hj;unfold H;omega) hi,
    flag_ge ((flag_const _ _).add (u.mul a)) (((T.hV _ _).mul 16).add (flag_const _ _))
      (by intro j hj;have := Nat.mul_le_mul (hf j hj) ha;unfold H;omega)
      (by intro j hj;have := T.bV 0 hj;unfold H;omega) hi] at high
  unfold delta
  omega

theorem distance (x : ℕ) : (delta x:ℚ) = |(x:ℚ)-131072| := by
  unfold delta
  by_cases h : 131072 ≤ x
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,abs_of_nonneg (by
      have hh : (131072:ℚ) ≤ x := by exact_mod_cast h
      linarith)]
    norm_num
  · have e : x≤131072 := by omega
    rw [Nat.sub_eq_zero_of_le e,Nat.zero_add,Nat.cast_sub e,abs_of_nonpos (by
      have hh : (x:ℚ) ≤ 131072 := by exact_mod_cast e
      linarith)]
    norm_num

theorem size (h : Good T a b) (x z : ℕ) :
    8*|T.rate a b x z| ≤ max 0 (reach a (degree a) x z-17) := by
  have lo := h.low
  have ha := h.ordered.trans h.high
  have ha' : (0:ℚ)<a := by exact_mod_cast (show 0<a by omega)
  unfold rate
  split
  · rename_i inside
    by_cases nz : T.val b x z = 131072
    · simp [nz]
    have ix := index inside.1 inside.2
    obtain ⟨dx,dy⟩ := loc h.toBounds h.axes inside.1 inside.2
    have hh := h.walls
    simp only [walls,Bool.and_eq_true] at hh
    have t := limitAt hh.1.1 (((T.hX _).add (T.hY _)).mul 2) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) ha ix nz
    have l := limitAt hh.1.2 (((T.hX _).mul 2).add (T.hY _)) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) ha ix nz
    have r := limitAt hh.2 ((T.hX _).add ((T.hY _).mul 2)) (by omega)
      (by intro j hj;have := T.bX hj;have := T.bY hj;omega) ha ix nz
    rw [dx,dy] at t l r
    have t' : (16:ℚ)*delta (T.val b x z)+((x:ℚ)+z)*2*a ≤ ((28*a-52:ℕ):ℚ)*a :=
      by exact_mod_cast t
    have l' : (16:ℚ)*delta (T.val b x z)+((x:ℚ)*2+z)*a ≤ ((27*a-43:ℕ):ℚ)*a :=
      by exact_mod_cast l
    have r' : (16:ℚ)*delta (T.val b x z)+((x:ℚ)+z*2)*a ≤ ((27*a-43:ℕ):ℚ)*a :=
      by exact_mod_cast r
    rw [Nat.cast_sub (by omega),distance] at t' l' r'
    push_cast at t' l' r'
    apply le_trans _ (le_max_right _ _)
    rw [abs_div,abs_of_pos ha',le_sub_iff_add_le]
    unfold reach degree
    rw [le_min_iff,le_min_iff,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith
  · simp

theorem zeroAt (h : Good T a b) (e : width b ≤ x+z+1) : T.rate a b x z = 0 := by
  have ha := h.ordered
  have hx : (14:ℚ)*a ≤ (x:ℚ)+z+1 := by
    exact_mod_cast (show 14*a ≤ x+z+1 by unfold width at e;omega)
  have r : reach a (degree a) x z ≤ 17 :=
    (min_le_left _ _).trans (by linarith)
  have k := size h x z
  rw [max_eq_left (by linarith)] at k
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

end E612.Odd.Cross.Strip.Slab.Board
