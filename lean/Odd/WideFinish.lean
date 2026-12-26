import Odd.TileFinish
import Odd.WideBlock205
import Odd.RadialLocal

/-! Explicit classification outside 439 external positions. -/
namespace E612.Odd.Wide
open Progress (rule)
open Cross.Strip.Slab.Gully.Tile.Wide (claim205)
variable {r t d : ℕ}

def remaining (r t : ℕ) :=
  (t=8 ∧ 46≤r ∧ r≤85) ∨ (t=9 ∧ 42≤r ∧ r≤192) ∨ (t=9 ∧ 208≤r ∧ r≤455)
instance : Decidable (remaining r t) := by unfold remaining;infer_instance

theorem three (lo : 205≤r) (hi : r≤207) (hd : d=9*(3*r-1)) : Claim r d :=
  claim205 lo hi hd

theorem explicit_iff (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1)) (done : ¬ remaining r t) :
    Claim r d ↔ rule r t := by
  subst d
  by_cases old : Tile.remaining r t
  · unfold Tile.remaining at old
    unfold remaining at done
    have k : t=9 ∧ 205≤r ∧ r≤207 := by omega
    obtain ⟨rfl,l,u⟩ := k
    exact iff_of_true (three l u rfl) (by unfold rule;omega)
  exact Tile.explicit_iff hr ht rfl old

theorem original (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1)) (done : ¬remaining r t) :
    (∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    (r=2 ∨ t≤9 ∨ (t=10 ∧ (r≤9 ∨ r=12)) ∨ (t=11 ∧ r≤15) ∨
     (r≤7 ∧ t≤13) ∨ (r≤6 ∧ t≤14) ∨ (r≤4 ∧ t≤16) ∨ (r≤3 ∧ t≤21)) :=
  (eventual_iff hr).trans (explicit_iff hr ht hd done)

theorem through207 (l : 193≤r) (h : r≤207) (ht : 1 ≤ t) (hd : d=t*(3*r-1)) :
    Eventual r d ↔ t≤9 := by
  rw [eventual_iff (by omega : 2≤r),
    explicit_iff (by omega) ht hd (by unfold remaining;omega)]
  unfold rule
  omega

theorem exact_reduction :
    (∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) → (Eventual r d ↔ rule r t)) ↔
    (∀ r : ℕ, 46≤r → r≤85 → Eventual r (8*(3*r-1))) ∧
    (∀ r : ℕ, 42≤r → r≤192 → Eventual r (9*(3*r-1))) ∧
    (∀ r : ℕ, 208≤r → r≤455 → Eventual r (9*(3*r-1))) := by
  rw [Tile.exact_reduction]
  constructor
  · exact fun ⟨x,y,z⟩ => ⟨x,y,fun r l h => z r (by omega) h⟩
  rintro ⟨x,y,z⟩
  refine ⟨x,y,?_⟩
  intro r l h
  by_cases e : 208≤r
  · exact z r e h
  exact (eventual_iff (by omega)).mpr (three l (by omega) rfl)

/-- With unrestricted labels the regional formulation is exact. This
does not claim the existence of a small family of cells. -/
theorem regional_reduction (g h : ℕ → ℝ) :
    (∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) → (Eventual r d ↔ rule r t)) ↔
    (∃ M, Radial.Regions M g 46 85 8) ∧ (∃ M, Radial.Regions M h 42 192 9) ∧
    (∀ r : ℕ, 208≤r → r≤455 → Eventual r (9*(3*r-1))) := by
  rw [exact_reduction,Radial.regions_all (by decide) (by decide),
    Radial.regions_all (by decide) (by decide)]

theorem requires_variation8 {M : Jump.Model} {g : ℕ → ℝ}
    (ok : Radial.Regions M g 46 85 8) (A : Port.Rate) :
    ¬ (∀ r, 46≤r → r≤85 → M.value r = A) := by
  intro h
  apply Radial.no_base8 A g
  intro r l u
  have e := (Radial.regions_iff (by decide)).mp ok r l u
  unfold Radial.value at e
  rwa [h r l u] at e

theorem requires_variation9 {M : Jump.Model} {g : ℕ → ℝ}
    (ok : Radial.Regions M g 42 192 9) (A : Port.Rate) :
    ¬ (∀ r, 42≤r → r≤192 → M.value r = A) := by
  intro h
  apply Radial.no_base9 A g
  intro r l u
  have e := (Radial.regions_iff (by decide)).mp ok r l u
  unfold Radial.value at e
  rwa [h r l u] at e

theorem inventory :
    (Cross.Strip.intervals.filter (fun v => decide (208 ≤ v.1 ∧ v.1 ≤ 455))).length = 63 ∧
    ((List.range 456).filter (fun i => decide (remaining i 8))).length = 40 ∧
    ((List.range 456).filter (fun i => decide (remaining i 9))).length = 399 :=
  by decide +kernel

end E612.Odd.Wide
