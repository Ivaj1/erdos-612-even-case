import OddProgress
import Odd.GraphTally
import Odd.NoDescent
import Odd.WidthExamples

/-! Part (ii). The explicit results of OddProgress are unchanged.
The new quadratic decision procedure is a fallback. The first failure
criterion really does require an obstruction at every smaller rank. -/
namespace E612.Odd.Scalar
open Progress Phase
variable {r t d : ℕ}

def solve (r t : ℕ) : Bool :=
  match verdict r t with
  | some x => x
  | none => Mark.evaluate r t

theorem same (hr : 2 ≤ r) (ht : 0 < t) : solve r t = resolve r t := by
  unfold solve resolve
  cases verdict r t with
  | none => exact Mark.same hr ht
  | some _ => rfl

theorem solve_iff (hr : 2 ≤ r) (ht : 0 < t) :
    solve r t = true ↔ Claim r (t*(3*r-1)) := by rw [same hr ht,resolve_iff hr ht]

theorem degree (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    solve r (d/(3*r-1)) = true := by
  have ht : 0 < d/(3*r-1) := Nat.div_pos (Nat.le_of_dvd (by omega) hm) (by omega)
  rw [same hr ht,resolve_original hr hd hm]

theorem eventual (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Eventual r d ↔ solve r (d/(3*r-1)) = true := by
  have ht : 0 < d/(3*r-1) := Nat.div_pos (Nat.le_of_dvd (by omega) hm) (by omega)
  rw [same hr ht,resolve_eventual hr hd hm]

theorem sharp (hr : 2 ≤ r) (ht : 0 < t) :
    solve r t = true ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
      r*t*(G.diam+1) ≤ Fintype.card V := by
  rw [same hr ht,resolve_sharp hr ht]

def obstruction (r t : ℕ) :=
  let d := t*(3*r-1)
  waiting r t ∧ ∃ n a, candidate r t d n a ∧
    ∀ s, 2 ≤ s → (s < r ∨ stop t ≤ s) → ∀ m, Function.Periodic m (3*n) →
      ¬project d (2*s) (t*(3*s-1)) a (excess d n a) m

theorem obstructed (h : obstruction r t) : ¬Claim r (t*(3*r-1)) := by
  obtain ⟨pend,n,a,test,_⟩ := h
  obtain ⟨hr,_,ht,top⟩ := waiting_bounds pend
  exact (search_iff hr ht top rfl).mpr ⟨n,a,test⟩

theorem induction_step (pend : waiting r t)
    (before : ∀ s, 2 ≤ s → s < r → Claim s (t*(3*s-1))) :
    ¬Claim r (t*(3*r-1)) ↔ obstruction r t := by
  obtain ⟨hr,_,ht,top⟩ := waiting_bounds pend
  refine ⟨?_,obstructed⟩
  intro no
  obtain ⟨n,a,h⟩ := (search_iff hr ht top rfl).mp no
  refine ⟨pend,n,a,h,?_⟩
  intro s hs e
  have yes : Claim s (t*(3*s-1)) := by
    rcases e with y|z
    · exact before s hs y
    exact (explicit_iff hs (by omega) (by unfold waiting;omega)).mpr (.inr (.inl top))
  exact h.block (by omega) (by omega) rfl hs yes

/-- A reduction of the missing direction. This is not an assertion
that the family of obstructions is empty. -/
theorem remaining :
    (∀ r t : ℕ, 2 ≤ r → 0 < t → (Claim r (t*(3*r-1)) ↔ rule r t)) ↔
      ¬∃ r t, obstruction r t := by
  rw [remaining_iff]
  constructor
  · rintro h ⟨r,t,x⟩
    exact obstructed x (h r t x.1)
  intro no r t
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro pend
    have tt := waiting_bounds pend
    have prev (s : ℕ) (hs : 2 ≤ s) (lt : s < r) : Claim s (t*(3*s-1)) := by
      by_cases p : waiting s t
      · exact ih s lt p
      exact (explicit_iff hs (by omega) p).mpr (.inr (.inl tt.2.2.2))
    by_contra bad
    exact no ⟨r,t,(induction_step pend prev).mp bad⟩

end E612.Odd.Scalar
