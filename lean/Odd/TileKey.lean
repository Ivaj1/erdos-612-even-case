import Odd.GullyTrace

/-! The index of a word is structural. Interning by the whole key is valid,
including across rows with different origins and different tilts. Each query
starts at an absolute coordinate. Its length counts increments, not points. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile
set_option maxHeartbeats 3200000
inductive Key where
  | step (delta : ℚ)
  | pair (left right : Key)
  deriving DecidableEq

def Key.read : Key → Trace
  | .step d => .single d
  | .pair l r => l.read.join r.read

def key (f : ℕ → ℚ) (c : ℚ) (x : ℕ) : ℕ → Key
  | 0 => .step (f (x+1) - f x - c)
  | k+1 => .pair (key f c x k) (key f c (x+2^k) k)

def line (f : ℕ → ℚ) (c : ℚ) (x i : ℕ) := f (x+i)-c*((x+i:ℕ):ℚ)

variable {f g : ℕ → ℚ} {c d : ℚ} {x y k n m : ℕ} {r s : Trace}

theorem combine (a : Trace.Valid (line f c x) n r)
    (b : Trace.Valid (line f c (x+n)) m s) : Trace.Valid (line f c x) (n+m) (r.join s) := by
  apply a.join
  rw [show (fun i => line f c x (n+i)) = line f c (x+n) by funext i; simp only [line,Nat.add_assoc]]
  exact b

theorem key_valid (f : ℕ → ℚ) (c : ℚ) (x k : ℕ) :
    Trace.Valid (line f c x) (2^k) (key f c x k).read := by
  induction k generalizing x with
  | zero =>
    have e : line f c x 1 - line f c x 0 = f (x+1) - f x - c := by
      simp only [line,Nat.add_zero,Nat.cast_add,Nat.cast_one]
      ring
    simpa only [e,key,Key.read,pow_zero] using Trace.step (line f c x)
  | succ k ih =>
    rw [key,Key.read,pow_succ,mul_two]
    exact combine (ih _) (ih _)

/-- Child references are aligned in the original line, even at a seam. -/
theorem aligned_children (e : 2^(k+1) ∣ x) : 2^k ∣ x ∧ 2^k ∣ x+2^k := by
  have h : 2^k ∣ x := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) e
  exact ⟨h,dvd_add h (dvd_refl _)⟩

theorem key_iff :
    key f c x k = key g d y k ↔
    ∀ i, i<2^k → f (x+i+1)-f (x+i)-c = g (y+i+1)-g (y+i)-d := by
  induction k generalizing x y with
  | zero =>
    rw [key,key,Key.step.injEq,pow_zero]
    exact ⟨fun h i l => by rw [show i=0 by omega]; exact h, fun h => h 0 (by decide)⟩
  | succ k ih =>
    rw [key,key,Key.pair.injEq,ih,ih,pow_succ,mul_two]
    constructor
    · rintro ⟨u,v⟩ i hi
      by_cases j : i<2^k
      · exact u i j
      have q := v (i-2^k) (by omega)
      rwa [show x+2^k+(i-2^k)=x+i by omega,show y+2^k+(i-2^k)=y+i by omega] at q
    intro h
    refine ⟨fun i hi => h i (by omega),?_⟩
    intro i hi
    simpa only [Nat.add_assoc] using h (2^k+i) (by omega)

def fits (x n k : ℕ) : Prop := 2^k ∣ x ∧ 2^k ≤ n
instance (x n k : ℕ) : Decidable (fits x n k) := by unfold fits;infer_instance

def level (x n : ℕ) := Nat.findGreatest (fits x n) n

theorem level_ok (x : ℕ) (v : 0<n) : fits x n (level x n) :=
  Nat.findGreatest_spec (Nat.zero_le _) (by simp [fits]; omega)

theorem largest (h : fits x n k) : k ≤ level x n :=
  Nat.le_findGreatest (k.lt_two_pow_self.le.trans h.2) h

/-- Reassemble the aligned pieces. A singleton interval uses no increments. -/
def query (f : ℕ → ℚ) (c : ℚ) (x n : ℕ) : Trace :=
  if n=0 then ⟨0,0,0⟩ else
    let k := level x n
    (key f c x k).read.join (query f c (x+2^k) (n-2^k))
termination_by n
decreasing_by
  have : 0<2^(level x n) := by positivity
  omega

theorem query_valid (f : ℕ → ℚ) (c : ℚ) (x n : ℕ) :
    Trace.Valid (line f c x) n (query f c x n) := by
  rw [query]
  split
  · subst n;exact Trace.point _
  · rename_i hn
    let k := level x n
    have h : fits x n k := level_ok _ (by omega)
    have r := combine (key_valid f c x k) (query_valid f c (x+2^k) (n-2^k))
    rwa [Nat.add_sub_of_le h.2] at r
termination_by n
decreasing_by
  have : 0<2^(level x n) := by positivity
  omega

end E612.Odd.Cross.Strip.Slab.Gully.Tile
