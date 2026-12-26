import Odd.AtlasJump
import Odd.AtlasQuery

/-! Erdős 612(ii). The six continuous price functions are proved in Lean.
The remaining price and C11 obligations are isolated in Atlas.Pending. -/
namespace E612.Odd.Atlas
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

theorem complete_tail (hr : 1600 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔ t ≤ 9 := by
  rw [original (by omega) ht hd (by rw [remaining_iff];omega)]
  omega

theorem tail_eventual (hr : 1600 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) :
    Eventual r d ↔ t ≤ 9 := by
  rw [eventual_iff (by omega : 2 ≤ r)]
  exact complete_tail hr ht hd

theorem other_columns (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) (h8 : t≠8) (h9 : t≠9) :
    Eventual r d ↔ rule r t :=
  asymptotic hr ht hd (by rw [remaining_iff];omega)

theorem through_seven (hr : 2 ≤ r) (ht : 1 ≤ t) (hi : t≤7) (hd : d=t*(3*r-1)) :
    Eventual r d := by
  apply (other_columns hr ht hd (by omega) (by omega)).2
  unfold rule
  omega

/-- An equivalence with the remaining *graph statements*, independent of any
chosen certificate format. It specifies exactly what an alternative proof
must still establish. -/
theorem finite_reduction :
    (∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) → (Eventual r d ↔ rule r t)) ↔
    (∀ r : ℕ, 24≤r → r≤114 → Eventual r (8*(3*r-1))) ∧
    (∀ r : ℕ, 24≤r → r≤1599 → Eventual r (9*(3*r-1))) := by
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
end E612.Odd.Atlas
