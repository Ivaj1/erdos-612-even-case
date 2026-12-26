import Odd.AnchorQuery

/-! Erdős 612(ii). The complete classification is equivalent to 484
positive graph statements. Pending records sufficient proof data. -/
namespace E612.Odd.Anchor
open Progress (rule)
variable {r t d : ℕ}

theorem original (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) (done : ¬remaining r t) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔
    (r=2 ∨ t≤9 ∨ (t=10 ∧ (r≤9 ∨ r=12)) ∨ (t=11 ∧ r≤15) ∨
     (r≤7 ∧ t≤13) ∨ (r≤6 ∧ t≤14) ∨ (r≤4 ∧ t≤16) ∨ (r≤3 ∧ t≤21)) := by
  subst d
  exact explicit_iff hr ht done

theorem asymptotic (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) (done : ¬remaining r t) :
    Eventual r d ↔ rule r t := by
  subst d
  rw [eventual_iff hr,explicit_iff hr ht done]

theorem complete_tail (hr : 475 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔ t ≤ 9 := by
  rw [original (by omega) ht hd (by rw [remaining_iff];omega)]
  omega

theorem tail_eventual (hr : 475 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) :
    Eventual r d ↔ t ≤ 9 := by
  rw [eventual_iff (by omega : 2 ≤ r)]
  exact complete_tail hr ht hd

theorem complete_initial (hr : 2 ≤ r) (lo : r ≤ 37) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) :
    Eventual r d ↔ rule r t :=
  asymptotic hr ht hd (by rw [remaining_iff];omega)

theorem other_columns (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) (h8 : t≠8) (h9 : t≠9) :
    Eventual r d ↔ rule r t :=
  asymptotic hr ht hd (by rw [remaining_iff];omega)

theorem through_seven (hr : 2 ≤ r) (ht : 1 ≤ t) (hi : t≤7) (hd : d=t*(3*r-1)) :
    Eventual r d := by
  apply (other_columns hr ht hd (by omega) (by omega)).2
  unfold rule
  omega

/-- The extra statement needed at a single pair is positive on the two strips. -/
theorem exact_remainder (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) :
    (Eventual r d ↔ rule r t) ↔ (remaining r t → Eventual r d) := by
  by_cases u : remaining r t
  · have h : rule r t := by
      rw [remaining_iff] at u
      unfold rule
      omega
    exact ⟨fun k _ => k.mpr h,fun k => iff_of_true (k u) h⟩
  exact iff_of_true (asymptotic hr ht hd u) (fun h => (u h).elim)

/-- An equivalence with the remaining *graph statements*, independent of any
chosen certificate format. It specifies exactly what an alternative proof
must still establish. -/
theorem finite_reduction :
    (∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) → (Eventual r d ↔ rule r t)) ↔
    (∀ r : ℕ, 42≤r → r≤88 → Eventual r (8*(3*r-1))) ∧
    (∀ r : ℕ, 38≤r → r≤474 → Eventual r (9*(3*r-1))) := by
  constructor
  · intro h
    constructor
    · intro r a _
      exact (h r 8 _ (by omega) (by decide) rfl).2 (by unfold rule;omega)
    · intro r a _
      exact (h r 9 _ (by omega) (by decide) rfl).2 (by unfold rule;omega)
  rintro ⟨e,n⟩ r t d hr ht hd
  by_cases u : remaining r t
  · rw [remaining_iff] at u
    subst d
    rcases u with ⟨rfl,a,b⟩|⟨rfl,a,b⟩
    · exact iff_of_true (e r a b) (by unfold rule;omega)
    · exact iff_of_true (n r a b) (by unfold rule;omega)
  exact asymptotic hr ht hd u

/-- The outstanding hypotheses are just the two classes of discrete witnesses. -/
theorem conditional (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) (c : Pending) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔ rule r t := by
  subst d
  exact pending_iff hr ht c

theorem conditional_eventual (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) (c : Pending) :
    Eventual r d ↔ rule r t := by
  subst d
  rw [eventual_iff hr, pending_iff hr ht c]

theorem block_inventory :
    (Cross.Strip.intervals.filter (fun v => decide (v.1 ≤ 474))).length = 71 ∧
    (Cross.Strip.intervals.filter (fun v => decide (v.1 ≤ 474))).all
      (fun v => decide (v.2 ≤ 476)) = true ∧
    (Cross.Strip.intervals.filter (fun v => decide (v.1 ≤ 474))).getLast? =
      some (471,476) := by decide +kernel

/-- The outstanding grids can equivalently be supplied in the reflected format.
The frontier inequalities on their decoded entries are still obligations. -/
theorem reduced_pending :
    Pending ↔
      (∀ {r t}, individual r t → Rim.Evidence r t) ∧
      (∀ v ∈ Cross.Strip.intervals, v.1 ≤ 474 →
        ∃ V, Cross.Strip.Fixed.Reduced v.1 v.2 V) := by
  constructor
  · intro h
    exact ⟨h.c11,fun v hv hl => Cross.Strip.Fixed.reduced_iff.mp (h.grid v hv hl)⟩
  rintro ⟨h,g⟩
  exact ⟨h,fun v hv hl => Cross.Strip.Fixed.reduced_iff.mpr (g v hv hl)⟩

/-- Total algorithm. The fallback covers only the 484 outstanding evaluations. -/
def evaluate (r t : ℕ) : Bool := by
  letI : Decidable (rule r t) := by unfold rule;infer_instance
  exact if remaining r t then Scalar.solve r t else decide (rule r t)

theorem algorithm (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) :
    Eventual r d ↔ evaluate r t = true := by
  subst d
  rw [eventual_iff hr]
  unfold evaluate
  split_ifs with h
  · exact (Scalar.solve_iff hr ht).symm
  let : Decidable (rule r t) := by unfold rule;infer_instance
  rw [decide_eq_true_eq]
  exact explicit_iff hr ht h

theorem admissible (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    evaluate r (d/(3*r-1)) = true :=
  algorithm hr (Nat.div_pos (Nat.le_of_dvd (by omega) hm) (by omega)) (Nat.div_mul_cancel hm).symm

/-- The exact equivalence with a finite calculation does not evaluate that
calculation. This is separate from the unconditional formula outside the strips. -/
noncomputable def residualTest : Bool :=
  (List.range 47).all (fun n => Scalar.solve (42+n) 8) &&
    (List.range 437).all (fun n => Scalar.solve (38+n) 9)

theorem finite_test :
    (∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) → (Eventual r d ↔ rule r t)) ↔
    residualTest=true := by
  rw [finite_reduction]
  simp only [residualTest,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨e,n⟩
    constructor
    · intro i hi
      exact (Scalar.solve_iff (by omega) (by decide)).mpr
        ((eventual_iff (by omega)).mp (e _ (by omega) (by omega)))
    · intro i hi
      exact (Scalar.solve_iff (by omega) (by decide)).mpr
        ((eventual_iff (by omega)).mp (n _ (by omega) (by omega)))
  rintro ⟨e,n⟩
  constructor
  · intro i hi hu
    have h := e (i-42) (by omega)
    rw [show 42+(i-42)=i by omega] at h
    exact (eventual_iff (by omega)).mpr ((Scalar.solve_iff (by omega) (by decide)).mp h)
  · intro i hi hu
    have h := n (i-38) (by omega)
    rw [show 38+(i-38)=i by omega] at h
    exact (eventual_iff (by omega)).mpr ((Scalar.solve_iff (by omega) (by decide)).mp h)

end E612.Odd.Anchor
