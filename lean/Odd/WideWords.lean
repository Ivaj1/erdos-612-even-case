import Std

/-!
27-bit specialization of Layer.Words. Parallel comparisons of small naturals. The kernel's ordinary reduction of
Nat operations checks many lanes at once. All claims about individual lanes,
including absence of carries and borrows, are proved below.
-/
namespace E612.WideWords

def B : Nat := 2^27
def H : Nat := 2^26
theorem bpos : 0 < B := by decide

def dig (a i : Nat) : Nat := (a >>> (27*i)) % B
def ones (n : Nat) : Nat := ((1 <<< (27*n)) - 1) / (B-1)
def stairs (n : Nat) : Nat := (n * (1 <<< (27*n)) - B * ones n) / (B-1)

/-- Lanes in increasing order of significance. Used only in proofs. -/
def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + B * pack n (fun i => f (i+1))

variable {b x y n i : Nat} {f g : Nat → Nat}

theorem dig_eq (a i : Nat) : dig a i = a / B^i % B := by
  simp [dig, B, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem pack_add (n : Nat) (f g : Nat → Nat) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ih (fun i => f (i+1)) (fun i => g (i+1))]
    rw [Nat.mul_add]; ac_rfl

theorem pack_mul (n a : Nat) (f : Nat → Nat) :
    pack n (fun i => f i * a) = pack n f * a := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ih (fun i => f (i+1))]
    rw [Nat.add_mul, Nat.mul_assoc]

theorem pack_mono (h : ∀ i < n, f i ≤ g i) : pack n f ≤ pack n g := by
  induction n generalizing f g with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (h 0 (by omega)) (Nat.mul_le_mul_left _
      (ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) (fun i hi => h _ (by omega))))

theorem pack_lt (hf : ∀ i < n, f i < B) : pack n f < B^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (f := fun i => f (i+1)) fun i hi => hf _ (by omega)
    rw [pack, Nat.pow_succ']
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (hf 0 (by omega)) _)
      (by rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)

theorem dig_succ (x i : Nat) : dig x (i+1) = dig (x/B) i := by
  rw [dig_eq, dig_eq, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem dig_pack (hf : ∀ i < n, f i < B) (hi : i < n) :
    dig (pack n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack]
    have h := hf 0 (by omega)
    cases i with
    | zero => simp [dig_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    | succ i =>
      rw [dig_succ, Nat.add_mul_div_left _ _ bpos, Nat.div_eq_of_lt h, Nat.zero_add]
      exact ih (f := fun i => f (i+1)) (fun i hi => hf _ (by omega)) (by omega)

theorem pack_dig (hx : x < B^n) : pack n (dig x) = x := by
  induction n generalizing x with
  | zero => simp [pack] at *; omega
  | succ n ih =>
    rw [pack]
    simp only [dig_succ, ih (x := x/B) ((Nat.div_lt_iff_lt_mul bpos).mpr
      (by rwa [← Nat.pow_succ])), dig_eq x 0, Nat.pow_zero, Nat.div_one, Nat.mod_add_div]

theorem shift_eq (n : Nat) : 1 <<< (27*n) = B^n := by
  simp [Nat.shiftLeft_eq, B, Nat.pow_mul]

theorem ones_equation (n : Nat) : pack n (fun _ => 1) * (B-1) + 1 = B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ', ← ih]
    have hB := bpos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem pack_ones (n : Nat) : pack n (fun _ => 1) = ones n := by
  have h := ones_equation n
  unfold ones
  rw [shift_eq, ← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide : 0 < B-1)]

theorem pack_const (n a : Nat) : pack n (fun _ => a) = ones n * a := by
  rw [← pack_ones, ← pack_mul]
  simp

theorem pack_stairs (n : Nat) : pack n (fun i => i) = stairs n := by
  have h : pack n (fun i => i) * (B-1) + B * pack n (fun _ => 1) = n * B^n := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack, Nat.zero_add, pack_add n (fun i => i) (fun _ => 1), pack, Nat.pow_succ']
      calc
        _ = B * (pack n (fun i => i) * (B-1) + B * pack n (fun _ => 1)) +
            B * (pack n (fun _ => 1) * (B-1) + 1) := by
              simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] <;> ac_rfl
        _ = _ := by
          rw [ih, ones_equation]
          simp only [Nat.add_mul, Nat.one_mul]; ac_rfl
  unfold stairs
  rw [shift_eq, ← h, pack_ones, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide : 0 < B-1)]

/-- An arithmetic expression with the given lane expansion. -/
def Has (n x : Nat) (f : Nat → Nat) : Prop := pack n f = x

theorem Has.const (n a : Nat) : Has n (ones n * a) (fun _ => a) := pack_const n a
theorem Has.add (hx : Has n x f) (hy : Has n y g) :
    Has n (x+y) (fun i => f i + g i) := by
  unfold Has at *
  rw [pack_add, hx, hy]

theorem Has.mul (hx : Has n x f) (a : Nat) : Has n (x*a) (fun i => f i * a) := by
  unfold Has at *
  rw [pack_mul, hx]

theorem Has.get (hx : Has n x f) (hf : ∀ i < n, f i < B) (hi : i < n) :
    dig x i = f i := by
  unfold Has at hx
  rw [← hx, dig_pack hf hi]

def cut (n b x : Nat) := x &&& (ones n * b)

theorem dig_and (x y i : Nat) : dig (x &&& y) i = dig x i &&& dig y i := by
  simp only [dig, B, Nat.shiftRight_eq_div_pow, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem cut_le (x : Nat) (hb : b < B) (hi : i < n) : dig (cut n b x) i ≤ b := by
  rw [cut, dig_and, (Has.const n b).get (fun _ _ => hb) hi]
  exact Nat.and_le_right

theorem has_cut (n x : Nat) (hb : b < B) : Has n (cut n b x) (dig (cut n b x)) := by
  apply pack_dig
  apply Nat.lt_of_le_of_lt Nat.and_le_right
  rw [← pack_const]
  exact pack_lt (fun _ _ => hb)

theorem dig_right (x i j : Nat) : dig (x >>> (27*j)) i = dig x (i+j) := by
  simp only [dig, Nat.shiftRight_add, Nat.mul_add, Nat.add_comm (27*i)]

theorem dig_left (x i j : Nat) : dig (x <<< (27*j)) (i+j) = dig x i := by
  rw [dig_eq, dig_eq, Nat.shiftLeft_eq, Nat.pow_add, Nat.pow_mul]
  change x * B^j / (B^i * B^j) % B = _
  rw [Nat.mul_div_mul_right _ _ (Nat.pow_pos bpos)]

/-- Use the top bit of each lane as a comparison flag. Other bits are ignored. -/
def ge (n x y : Nat) := ones n * H + x - y
def flag (x i : Nat) := x.testBit (27*i + 26) = true

theorem flag_and {x y i : Nat} : flag (x &&& y) i ↔ flag x i ∧ flag y i := by
  simp [flag]

theorem flag_ge (hx : Has n x f) (hy : Has n y g)
    (hf : ∀ j < n, f j < H) (hg : ∀ j < n, g j < H) (hi : i < n) :
    flag (ge n x y) i ↔ g i ≤ f i := by
  have h : Has n (ge n x y) (fun j => H + f j - g j) := by
    have he : pack n (fun j => H + f j - g j) + y = ones n * H + x := by
      have hh := (Has.const n H).add hx
      rw [← show pack n g = y from hy, ← pack_add, ← show pack n _ = _ from hh]
      apply Nat.le_antisymm <;> apply pack_mono <;> intro j hj <;> have := hg j hj <;> omega
    unfold Has ge
    omega
  have hb : ∀ j < n, H + f j - g j < B := by
    intro j hj
    have := hf j hj
    unfold H B at *
    omega
  have hd := h.get hb hi
  unfold flag
  rw [← Nat.testBit_shiftRight]
  have hr : ((ge n x y >>> (27*i)) % B).testBit 26 = (ge n x y >>> (27*i)).testBit 26 := by
    simp only [B, Nat.testBit_mod_two_pow, show decide (26 < 27) = true by decide, Bool.true_and]
  rw [← hr, ← dig, hd]
  have hi' := hf i hi
  have hi'' := hg i hi
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  unfold H at *
  omega

theorem flag_mask (hi : i < n) : flag (ones n * H) i := by
  have h := (Has.const n H).get (fun _ _ => by decide) hi
  have ht := congrArg (fun x : Nat => x.testBit 26) h
  simp only [dig, B, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at ht
  simpa [flag, show H.testBit 26 = true by decide] using ht

theorem clear {x : Nat} (h : ones n * H &&& x = 0) (hi : i < n) : ¬flag x i := by
  intro hf
  have := flag_and.mpr ⟨flag_mask hi, hf⟩
  simp [h, flag] at this

end E612.WideWords
