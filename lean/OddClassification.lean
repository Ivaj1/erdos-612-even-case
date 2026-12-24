import Odd.Iteration
import Odd.Data9
import Odd.K19Negative
import Odd.Data10
import Odd.K21Negative
import Odd.Data11
import Odd.K23Negative
import Odd.Data12
import Odd.K25Negative
import Odd.K21Gap
import Odd.K23Gap
import Odd.Exact
import Odd.Small
import Odd.Window
import Odd.K7Negative
import Odd.K9Negative
import Odd.K11Negative
import Odd.Data3
import Odd.Data4
import Odd.Data5
import Odd.Data6
import Odd.Data7
import Odd.Data8
import Odd.K13Negative
import Odd.K15Negative
import Odd.K17Negative

/-!
Erdős–Pach–Pollack–Tuza (1989), page 79, conjecture (ii).
The unrestricted criterion is finite. The explicit evaluations below
bypass general enumeration for all the ranges stated.
-/
namespace E612.Odd

theorem k7_iff (t : ℕ) (ht : 0 < t) :
    Claim 3 (t*(3*3-1)) ↔ t ≤ 21 := by
  constructor
  · intro hc
    by_contra! h
    exact K7.false_from_22 t h hc
  · intro h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked3_3 rfl rfl rfl
    · exact via_table (by decide) ht checked3_4 rfl rfl rfl
    · exact via_table (by decide) ht checked3_5 rfl rfl rfl
    · exact via_table (by decide) ht checked3_6 rfl rfl rfl
    · exact via_table (by decide) ht checked3_7 rfl rfl rfl
    · exact via_table (by decide) ht checked3_8 rfl rfl rfl
    · exact via_table (by decide) ht checked3_9 rfl rfl rfl
    · exact via_table (by decide) ht checked3_10 rfl rfl rfl
    · exact via_table (by decide) ht checked3_11 rfl rfl rfl
    · exact via_table (by decide) ht checked3_12 rfl rfl rfl
    · exact via_table (by decide) ht checked3_13 rfl rfl rfl
    · exact via_table (by decide) ht checked3_14 rfl rfl rfl
    · exact via_table (by decide) ht checked3_15 rfl rfl rfl
    · exact via_table (by decide) ht checked3_16 rfl rfl rfl
    · exact via_table (by decide) ht checked3_17 rfl rfl rfl
    · exact via_table (by decide) ht checked3_18 rfl rfl rfl
    · exact via_table (by decide) ht checked3_19 rfl rfl rfl
    · exact via_table (by decide) ht checked3_20 rfl rfl rfl
    · exact via_table (by decide) ht checked3_21 rfl rfl rfl

theorem k9_iff (t : ℕ) (ht : 0 < t) :
    Claim 4 (t*(3*4-1)) ↔ t ≤ 16 := by
  constructor
  · intro hc
    by_contra! h
    exact K9.false_from_17 t h hc
  · intro h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked4_3 rfl rfl rfl
    · exact via_table (by decide) ht checked4_4 rfl rfl rfl
    · exact via_table (by decide) ht checked4_5 rfl rfl rfl
    · exact via_table (by decide) ht checked4_6 rfl rfl rfl
    · exact via_table (by decide) ht checked4_7 rfl rfl rfl
    · exact via_table (by decide) ht checked4_8 rfl rfl rfl
    · exact via_table (by decide) ht checked4_9 rfl rfl rfl
    · exact via_table (by decide) ht checked4_10 rfl rfl rfl
    · exact via_table (by decide) ht checked4_11 rfl rfl rfl
    · exact via_table (by decide) ht checked4_12 rfl rfl rfl
    · exact via_table (by decide) ht checked4_13 rfl rfl rfl
    · exact via_table (by decide) ht checked4_14 rfl rfl rfl
    · exact via_table (by decide) ht checked4_15 rfl rfl rfl
    · exact via_table (by decide) ht checked4_16 rfl rfl rfl

theorem k11_iff (t : ℕ) (ht : 0 < t) :
    Claim 5 (t*(3*5-1)) ↔ t ≤ 14 := by
  constructor
  · intro hc
    by_contra! h
    exact K11.false_from_15 t h hc
  · intro h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked5_3 rfl rfl rfl
    · exact via_table (by decide) ht checked5_4 rfl rfl rfl
    · exact via_table (by decide) ht checked5_5 rfl rfl rfl
    · exact via_table (by decide) ht checked5_6 rfl rfl rfl
    · exact via_table (by decide) ht checked5_7 rfl rfl rfl
    · exact via_table (by decide) ht checked5_8 rfl rfl rfl
    · exact via_table (by decide) ht checked5_9 rfl rfl rfl
    · exact via_table (by decide) ht checked5_10 rfl rfl rfl
    · exact via_table (by decide) ht checked5_11 rfl rfl rfl
    · exact via_table (by decide) ht checked5_12 rfl rfl rfl
    · exact via_table (by decide) ht checked5_13 rfl rfl rfl
    · exact via_table (by decide) ht checked5_14 rfl rfl rfl

theorem k13_iff (t : ℕ) (ht : 0 < t) :
    Claim 6 (t*(3*6-1)) ↔ t ≤ 14 := by
  constructor
  · intro hc
    by_contra! h
    exact K13.false_from_15 t h hc
  · intro h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked6_3 rfl rfl rfl
    · exact via_table (by decide) ht checked6_4 rfl rfl rfl
    · exact via_table (by decide) ht checked6_5 rfl rfl rfl
    · exact via_table (by decide) ht checked6_6 rfl rfl rfl
    · exact via_table (by decide) ht checked6_7 rfl rfl rfl
    · exact via_table (by decide) ht checked6_8 rfl rfl rfl
    · exact via_table (by decide) ht checked6_9 rfl rfl rfl
    · exact via_table (by decide) ht checked6_10 rfl rfl rfl
    · exact via_table (by decide) ht checked6_11 rfl rfl rfl
    · exact via_table (by decide) ht checked6_12 rfl rfl rfl
    · exact via_table (by decide) ht checked6_13 rfl rfl rfl
    · exact via_table (by decide) ht checked6_14 rfl rfl rfl

theorem k15_iff (t : ℕ) (ht : 0 < t) :
    Claim 7 (t*(3*7-1)) ↔ t ≤ 13 := by
  constructor
  · intro hc
    by_contra! h
    exact K15.false_from_14 t h hc
  · intro h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked7_3 rfl rfl rfl
    · exact via_table (by decide) ht checked7_4 rfl rfl rfl
    · exact via_table (by decide) ht checked7_5 rfl rfl rfl
    · exact via_table (by decide) ht checked7_6 rfl rfl rfl
    · exact via_table (by decide) ht checked7_7 rfl rfl rfl
    · exact via_table (by decide) ht checked7_8 rfl rfl rfl
    · exact via_table (by decide) ht checked7_9 rfl rfl rfl
    · exact via_table (by decide) ht checked7_10 rfl rfl rfl
    · exact via_table (by decide) ht checked7_11 rfl rfl rfl
    · exact via_table (by decide) ht checked7_12 rfl rfl rfl
    · exact via_table (by decide) ht checked7_13 rfl rfl rfl

theorem k17_iff (t : ℕ) (ht : 0 < t) :
    Claim 8 (t*(3*8-1)) ↔ t ≤ 11 := by
  constructor
  · intro hc
    by_contra! h
    exact K17.false_from_12 t h hc
  · intro h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked8_3 rfl rfl rfl
    · exact via_table (by decide) ht checked8_4 rfl rfl rfl
    · exact via_table (by decide) ht checked8_5 rfl rfl rfl
    · exact via_table (by decide) ht checked8_6 rfl rfl rfl
    · exact via_table (by decide) ht checked8_7 rfl rfl rfl
    · exact via_table (by decide) ht checked8_8 rfl rfl rfl
    · exact via_table (by decide) ht checked8_9 rfl rfl rfl
    · exact via_table (by decide) ht checked8_10 rfl rfl rfl
    · exact via_table (by decide) ht checked8_11 rfl rfl rfl

theorem k19_iff (t : ℕ) (ht : 0 < t) :
    Claim 9 (t*(3*9-1)) ↔ t ≤ 11 := by
  constructor
  · intro hc
    by_contra! h
    exact K19.false_from_12 t h hc
  · intro h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked9_3 rfl rfl rfl
    · exact via_table (by decide) ht checked9_4 rfl rfl rfl
    · exact via_table (by decide) ht checked9_5 rfl rfl rfl
    · exact via_table (by decide) ht checked9_6 rfl rfl rfl
    · exact via_table (by decide) ht checked9_7 rfl rfl rfl
    · exact via_table (by decide) ht checked9_8 rfl rfl rfl
    · exact via_table (by decide) ht checked9_9 rfl rfl rfl
    · exact via_table (by decide) ht checked9_10 rfl rfl rfl
    · exact via_table (by decide) ht checked9_11 rfl rfl rfl

theorem k21_iff (t : ℕ) (ht : 0 < t) :
    Claim 10 (t*(3*10-1)) ↔ t ≤ 11 ∧ t ≠ 10 := by
  constructor
  · intro hc
    refine ⟨?_,by intro e; subst t; exact K21.case10 hc⟩
    by_contra! h
    exact K21.false_from_12 t h hc
  · intro h
    obtain ⟨h,hne⟩ := h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked10_3 rfl rfl rfl
    · exact via_table (by decide) ht checked10_4 rfl rfl rfl
    · exact via_table (by decide) ht checked10_5 rfl rfl rfl
    · exact via_table (by decide) ht checked10_6 rfl rfl rfl
    · exact via_table (by decide) ht checked10_7 rfl rfl rfl
    · exact via_table (by decide) ht checked10_8 rfl rfl rfl
    · exact via_table (by decide) ht checked10_9 rfl rfl rfl
    · contradiction
    · exact via_table (by decide) ht checked10_11 rfl rfl rfl

theorem k23_iff (t : ℕ) (ht : 0 < t) :
    Claim 11 (t*(3*11-1)) ↔ t ≤ 11 ∧ t ≠ 10 := by
  constructor
  · intro hc
    refine ⟨?_,by intro e; subst t; exact K23.case10 hc⟩
    by_contra! h
    exact K23.false_from_12 t h hc
  · intro h
    obtain ⟨h,hne⟩ := h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked11_3 rfl rfl rfl
    · exact via_table (by decide) ht checked11_4 rfl rfl rfl
    · exact via_table (by decide) ht checked11_5 rfl rfl rfl
    · exact via_table (by decide) ht checked11_6 rfl rfl rfl
    · exact via_table (by decide) ht checked11_7 rfl rfl rfl
    · exact via_table (by decide) ht checked11_8 rfl rfl rfl
    · exact via_table (by decide) ht checked11_9 rfl rfl rfl
    · contradiction
    · exact via_table (by decide) ht checked11_11 rfl rfl rfl

theorem k25_iff (t : ℕ) (ht : 0 < t) :
    Claim 12 (t*(3*12-1)) ↔ t ≤ 11 := by
  constructor
  · intro hc
    by_contra! h
    exact K25.false_from_12 t h hc
  · intro h
    by_cases e : t ≤ 2
    · exact small (by decide) ht e
    have hlo : 3 ≤ t := by omega
    interval_cases t
    · exact via_table (by decide) ht checked12_3 rfl rfl rfl
    · exact via_table (by decide) ht checked12_4 rfl rfl rfl
    · exact via_table (by decide) ht checked12_5 rfl rfl rfl
    · exact via_table (by decide) ht checked12_6 rfl rfl rfl
    · exact via_table (by decide) ht checked12_7 rfl rfl rfl
    · exact via_table (by decide) ht checked12_8 rfl rfl rfl
    · exact via_table (by decide) ht checked12_9 rfl rfl rfl
    · exact via_table (by decide) ht checked12_10 rfl rfl rfl
    · exact via_table (by decide) ht checked12_11 rfl rfl rfl

/-- There is no threshold law in the multiplier, even at fixed rank.
The truth value is also nonmonotone in rank at fixed multiplier 10. -/
theorem switches :
    (Claim 10 (9*29) ∧ ¬Claim 10 (10*29) ∧ Claim 10 (11*29) ∧ ¬Claim 10 (12*29)) ∧
    (Claim 11 (9*32) ∧ ¬Claim 11 (10*32) ∧ Claim 11 (11*32) ∧ ¬Claim 11 (12*32)) ∧
    (Claim 9 (10*26) ∧ ¬Claim 10 (10*29) ∧ ¬Claim 11 (10*32) ∧ Claim 12 (10*35)) := by
  refine ⟨⟨?_, K21.case10, ?_, K21.false_from_12 12 le_rfl⟩,
    ⟨?_, K23.case10, ?_, K23.false_from_12 12 le_rfl⟩, ?_, K21.case10, K23.case10, ?_⟩
  · exact (k21_iff 9 (by decide)).mpr (by decide)
  · exact (k21_iff 11 (by decide)).mpr (by decide)
  · exact (k23_iff 9 (by decide)).mpr (by decide)
  · exact (k23_iff 11 (by decide)).mpr (by decide)
  · exact (k19_iff 10 (by decide)).mpr (by decide)
  · exact (k25_iff 10 (by decide)).mpr (by decide)

/-- An absolute cutoff, independent of rank. -/
theorem uniform_false {r t : ℕ} (hr : 3 ≤ r) (ht : 419 ≤ t) : ¬Claim r (t*(3*r-1)) := by
  by_cases h : 9 ≤ r
  · exact window h ht
  interval_cases r
  · exact K7.false_from_22 t (by omega)
  · exact K9.false_from_17 t (by omega)
  · exact K11.false_from_15 t (by omega)
  · exact K13.false_from_15 t (by omega)
  · exact K15.false_from_14 t (by omega)
  · exact K17.false_from_12 t (by omega)

def high (r t : ℕ) : Prop :=
  419 ≤ t ∨ 12*(2*r-1) ≤ t ∨
  (39 ≤ r ∧ 3*(2*r-1) ≤ t) ∨ (110 ≤ r ∧ 5*(2*r-1) ≤ 2*t) ∨
  (17010 ≤ r ∧ 153 ≤ t)

instance (r t : ℕ) : Decidable (high r t) := by unfold high; infer_instance

theorem high_false {r t : ℕ} (hr : 9 ≤ r) (h : high r t) : ¬Claim r (t*(3*r-1)) := by
  rcases h with h|h|⟨r₁,t₁⟩|⟨r₂,t₂⟩|⟨r₃,t₃⟩
  · exact uniform_false (by omega) h
  · exact Arc.four (by omega) h
  · exact wider r₁ t₁
  · exact broad r₂ t₂
  · exact Uniform.asymptotic r₃ t₃

/-- The explicit cases are checked first. Only the remaining strip needs
the unrestricted finite decision procedure. -/
def answer (r t : ℕ) : Bool :=
  if r = 2 then true
  else if r = 3 then decide (t ≤ 21)
  else if r = 4 then decide (t ≤ 16)
  else if r = 5 then decide (t ≤ 14)
  else if r = 6 then decide (t ≤ 14)
  else if r = 7 then decide (t ≤ 13)
  else if r = 8 then decide (t ≤ 11)
  else if r = 9 then decide (t ≤ 11)
  else if r = 10 then decide (t ≤ 11 ∧ t ≠ 10)
  else if r = 11 then decide (t ≤ 11 ∧ t ≠ 10)
  else if r = 12 then decide (t ≤ 11)
  else if t ≤ 2 then true
  else if high r t then false
  else if test r t then false
  else relax r t

/-- A usable inventory of multipliers that reach the general decision procedure. -/
def pending (r t : ℕ) : Bool := decide (13 ≤ r ∧ 3 ≤ t ∧ ¬high r t) && !(test r t)

def inventory (r : ℕ) := (List.range 419).filter (pending r)

theorem mem_inventory {r t : ℕ} : t ∈ inventory r ↔
    13 ≤ r ∧ 3 ≤ t ∧ ¬high r t ∧ test r t = false := by
  simp only [inventory,List.mem_filter,List.mem_range,pending,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨_,⟨hr,ht,h⟩,he⟩
    exact ⟨hr,ht,h,he⟩
  · rintro ⟨hr,ht,h,he⟩
    have lt : t < 419 := by
      by_contra! bad
      exact h (Or.inl bad)
    exact ⟨lt,⟨hr,ht,h⟩,he⟩

theorem inventory_answer {r t : ℕ} (h : t ∈ inventory r) :
    answer r t = relax r t := by
  obtain ⟨hr,ht,hh,he⟩ := mem_inventory.mp h
  unfold answer
  rw [ite_eq_right (show r ≠ 2 by omega),
    ite_eq_right (show r ≠ 3 by omega),
    ite_eq_right (show r ≠ 4 by omega),
    ite_eq_right (show r ≠ 5 by omega),
    ite_eq_right (show r ≠ 6 by omega),
    ite_eq_right (show r ≠ 7 by omega),
    ite_eq_right (show r ≠ 8 by omega),
    ite_eq_right (show r ≠ 9 by omega),
    ite_eq_right (show r ≠ 10 by omega),
    ite_eq_right (show r ≠ 11 by omega),
    ite_eq_right (show r ≠ 12 by omega),
    ite_eq_right (show ¬ t ≤ 2 by omega),ite_eq_right hh,he,ite_eq_right (by decide : ¬false = true)]

set_option maxHeartbeats 4000000 in
theorem odd_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ answer r t = true := by
  have fallback := relax_iff hr ht
  unfold answer
  generalize relax r t = b at fallback ⊢
  by_cases h2 : r = 2
  · rw [ite_eq_left h2]
    subst r; exact iff_of_true (kitamura ht) rfl
  rw [ite_eq_right h2]
  by_cases h3 : r = 3
  · rw [ite_eq_left h3]
    subst r; rw [decide_eq_true_eq]; exact k7_iff t ht
  rw [ite_eq_right h3]
  by_cases h4 : r = 4
  · rw [ite_eq_left h4]
    subst r; rw [decide_eq_true_eq]; exact k9_iff t ht
  rw [ite_eq_right h4]
  by_cases h5 : r = 5
  · rw [ite_eq_left h5]
    subst r; rw [decide_eq_true_eq]; exact k11_iff t ht
  rw [ite_eq_right h5]
  by_cases h6 : r = 6
  · rw [ite_eq_left h6]
    subst r; rw [decide_eq_true_eq]; exact k13_iff t ht
  rw [ite_eq_right h6]
  by_cases h7 : r = 7
  · rw [ite_eq_left h7]
    subst r; rw [decide_eq_true_eq]; exact k15_iff t ht
  rw [ite_eq_right h7]
  by_cases h8 : r = 8
  · rw [ite_eq_left h8]
    subst r; rw [decide_eq_true_eq]; exact k17_iff t ht
  rw [ite_eq_right h8]
  by_cases h9 : r = 9
  · rw [ite_eq_left h9]
    subst r; rw [decide_eq_true_eq]; exact k19_iff t ht
  rw [ite_eq_right h9]
  by_cases h10 : r = 10
  · rw [ite_eq_left h10]
    subst r; rw [decide_eq_true_eq]; exact k21_iff t ht
  rw [ite_eq_right h10]
  by_cases h11 : r = 11
  · rw [ite_eq_left h11]
    subst r; rw [decide_eq_true_eq]; exact k23_iff t ht
  rw [ite_eq_right h11]
  by_cases h12 : r = 12
  · rw [ite_eq_left h12]
    subst r; rw [decide_eq_true_eq]; exact k25_iff t ht
  rw [ite_eq_right h12]
  by_cases hsmall : t ≤ 2
  · rw [ite_eq_left hsmall]
    exact iff_of_true (small hr ht hsmall) rfl
  rw [ite_eq_right hsmall]
  by_cases hlarge : high r t
  · rw [ite_eq_left hlarge]
    exact iff_of_false (high_false (by omega) hlarge) (by decide)
  rw [ite_eq_right hlarge]
  by_cases htest : test r t = true
  · rw [ite_eq_left htest]
    exact iff_of_false (test_false (by omega) ht htest) (by decide)
  rw [ite_eq_right htest]
  exact fallback

/-- The complete finite set of true multipliers at a fixed rank at least 3.
Evaluation of this list is expensive if the inventory is nonempty. -/
def trueMultipliers (r : ℕ) : List ℕ :=
  (List.range 419).filter (fun t => decide (0 < t) && answer r t)

theorem rank_list {r t : ℕ} (hr : 3 ≤ r) :
    t ∈ trueMultipliers r ↔ 0 < t ∧ Claim r (t*(3*r-1)) := by
  rw [trueMultipliers,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,ht,h⟩
    exact ⟨ht,(odd_iff (by omega) ht).mpr h⟩
  · rintro ⟨ht,h⟩
    have lim : t < 419 := by
      by_contra! bad
      exact uniform_false hr bad h
    exact ⟨lim,ht,(odd_iff (by omega) ht).mp h⟩

theorem eppt_ii {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Claim r d ↔ answer r (d/(3*r-1)) = true := by
  have e := Nat.div_mul_cancel hm
  have ht : 0 < d/(3*r-1) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at e
    omega
  have H := odd_iff hr ht
  rwa [e] at H

theorem original {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    answer r (d/(3*r-1)) = true := by
  rw [← eppt_ii hr hd hm]
  have e : ∀ N : ℕ, (3*(r:ℝ)-1)/(r*d) * N = (3*(r:ℝ)-1)/r * (N/d) := by
    intro N
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  simp only [e,Claim]

/-- Sharp integer form. The realization lemma also proves necessity of this
finite-order inequality, even when the original claim allows any additive C. -/
theorem sharp_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    answer r t = true ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
        r*t*(G.diam+1) ≤ Fintype.card V := by
  rw [← odd_iff hr ht]
  refine ⟨fun h => exact_diameter hr ht h,?_⟩
  intro hh
  apply from_count hr ht
  intro V _ G _ hc hcl hδ
  have := hh V G hc hcl hδ
  rw [Nat.mul_succ] at this
  omega

#print axioms Relax.evaluate_iff
#print axioms relax_iff
#print axioms mem_inventory
#print axioms inventory_answer
#print axioms rank_list
#print axioms classification
#print axioms exact_diameter
#print axioms uniform_false
#print axioms window
#print axioms Uniform.asymptotic
#print axioms eventual
#print axioms Uniform.large_rank
#print axioms high_false
#print axioms cycle_iff
#print axioms kitamura
#print axioms small
#print axioms Arc.three
#print axioms Arc.four
#print axioms K7.false_from_22
#print axioms K9.false_from_17
#print axioms K11.false_from_15
#print axioms K13.false_from_15
#print axioms K15.false_from_14
#print axioms K17.false_from_12
#print axioms k7_iff
#print axioms k9_iff
#print axioms k11_iff
#print axioms k13_iff
#print axioms k15_iff
#print axioms k17_iff
#print axioms k19_iff
#print axioms k21_iff
#print axioms k23_iff
#print axioms k25_iff
#print axioms switches
#print axioms sharp_iff
#print axioms odd_iff
#print axioms eppt_ii
#print axioms original
end E612.Odd
