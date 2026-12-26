import Odd.JumpFinish
import Odd.TileBlock199
import Odd.TileBlock202
import Odd.TileProbes

/-! Explicit formula outside the 442 residual positions. -/
namespace E612.Odd.Tile
open Progress (rule)
open Cross.Strip.Slab.Gully.Tile (claim199 claim202)
variable {r t d : ℕ}

def remaining (r t : ℕ) :=
  (t=8 ∧ 46≤r ∧ r≤85) ∨ (t=9 ∧ 42≤r ∧ r≤192) ∨ (t=9 ∧ 205≤r ∧ r≤455)
instance : Decidable (remaining r t) := by unfold remaining;infer_instance

theorem six (lo : 199 ≤ r) (hi : r ≤ 204) (hd : d=9*(3*r-1)) : Claim r d := by
  by_cases e : r ≤ 201
  · exact claim199 lo e hd
  exact claim202 (by omega) hi hd

theorem explicit_iff (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1)) (done : ¬ remaining r t) :
    Claim r d ↔ rule r t := by
  subst d
  by_cases old : Gully.remaining r t
  · rw [Gully.remaining_iff] at old
    unfold remaining at done
    have k : t=9 ∧ 199≤r ∧ r≤204 := by omega
    obtain ⟨rfl,l,u⟩ := k
    exact iff_of_true (six l u rfl) (by unfold rule;omega)
  exact Gully.explicit_iff hr ht old

theorem original (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1)) (done : ¬remaining r t) :
    (∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    (r=2 ∨ t≤9 ∨ (t=10 ∧ (r≤9 ∨ r=12)) ∨ (t=11 ∧ r≤15) ∨
     (r≤7 ∧ t≤13) ∨ (r≤6 ∧ t≤14) ∨ (r≤4 ∧ t≤16) ∨ (r≤3 ∧ t≤21)) :=
  (eventual_iff hr).trans (explicit_iff hr ht hd done)

theorem through204 (l : 193≤r) (h : r≤204) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) :
    Eventual r d ↔ t≤9 := by
  rw [eventual_iff (by omega : 2≤r),
    explicit_iff (by omega) ht hd (by unfold remaining;omega)]
  unfold rule
  omega

theorem exact_reduction :
    (∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) → (Eventual r d ↔ rule r t)) ↔
    (∀ r : ℕ, 46≤r → r≤85 → Eventual r (8*(3*r-1))) ∧
    (∀ r : ℕ, 42≤r → r≤192 → Eventual r (9*(3*r-1))) ∧
    (∀ r : ℕ, 205≤r → r≤455 → Eventual r (9*(3*r-1))) := by
  rw [Gully.finite_reduction]
  constructor
  · exact fun ⟨x,y,z⟩ => ⟨x,y,fun r l h => z r (by omega) h⟩
  rintro ⟨x,y,z⟩
  refine ⟨x,y,?_⟩
  intro r l h
  by_cases e : 205≤r
  · exact z r e h
  exact (eventual_iff (by omega)).mpr (six l (by omega) rfl)

theorem inventory :
    (Cross.Strip.intervals.filter (fun v => decide (205 ≤ v.1 ∧ v.1 ≤ 455))).length = 64 ∧
    ((List.range 456).filter (fun i => decide (remaining i 8))).length = 40 ∧
    ((List.range 456).filter (fun i => decide (remaining i 9))).length = 402 :=
  by decide +kernel

end E612.Odd.Tile
