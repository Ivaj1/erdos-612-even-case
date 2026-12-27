import Odd.FrostFinish
import Odd.RimeFinish
import Odd.Fan208
import Odd.Fan210
import Odd.Fan212
import Odd.Fan214
import Odd.Fan217
import Odd.Fan220
import Odd.Fan223
import Odd.Fan226
import Odd.Fan229
import Odd.Fan232
import Odd.Fan235

/-! Classify outside the three remaining ranges. Give a biconditional
with the exact graph assertions still needed for the full formula. -/
namespace E612.Odd.Fan
open Progress (rule)
open Cross.Strip.Slab.Gully.Tile.Wide (claim208 claim210 claim212 claim214 claim217 claim220 claim223 claim226 claim229 claim232 claim235)
set_option maxHeartbeats 4200000
variable {r t d : ℕ}

def remaining (r t : ℕ) := t=9 ∧
  ((42≤r ∧ r≤80) ∨ (117≤r ∧ r≤192) ∨ (238≤r ∧ r≤455))
instance : Decidable (remaining r t) := by unfold remaining;infer_instance

theorem blocks (lo : 208≤r) (hi : r≤237) (hd : d=9*(3*r-1)) : Claim r d := by
  by_cases k208 : r ≤ 209
  · exact claim208 (by omega) k208 hd
  by_cases k210 : r ≤ 211
  · exact claim210 (by omega) k210 hd
  by_cases k212 : r ≤ 213
  · exact claim212 (by omega) k212 hd
  by_cases k214 : r ≤ 216
  · exact claim214 (by omega) k214 hd
  by_cases k217 : r ≤ 219
  · exact claim217 (by omega) k217 hd
  by_cases k220 : r ≤ 222
  · exact claim220 (by omega) k220 hd
  by_cases k223 : r ≤ 225
  · exact claim223 (by omega) k223 hd
  by_cases k226 : r ≤ 228
  · exact claim226 (by omega) k226 hd
  by_cases k229 : r ≤ 231
  · exact claim229 (by omega) k229 hd
  by_cases k232 : r ≤ 234
  · exact claim232 (by omega) k232 hd
  exact claim235 (by omega) hi hd

theorem explicit_iff (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1)) (done : ¬ remaining r t) :
    Claim r d ↔ rule r t := by
  by_cases old : Wide.remaining r t
  · unfold Wide.remaining at old
    unfold remaining at done
    have k : t=8 ∨ (t=9 ∧ 81≤r ∧ r≤116) ∨ (t=9 ∧ 208≤r ∧ r≤237) := by omega
    rcases k with rfl|⟨rfl,l,u⟩|⟨rfl,l,u⟩
    · exact iff_of_true (eight hr hd) (by unfold rule;omega)
    · exact iff_of_true (rime l u hd) (by unfold rule;omega)
    · exact iff_of_true (blocks l u hd) (by unfold rule;omega)
  exact Wide.explicit_iff hr ht hd old

theorem original (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1)) (done : ¬remaining r t) :
    (∃ C : ℝ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/(r*d) * Fintype.card V + C) ↔
    (r=2 ∨ t≤9 ∨ (t=10 ∧ (r≤9 ∨ r=12)) ∨ (t=11 ∧ r≤15) ∨
     (r≤7 ∧ t≤13) ∨ (r≤6 ∧ t≤14) ∨ (r≤4 ∧ t≤16) ∨ (r≤3 ∧ t≤21)) :=
  (eventual_iff hr).trans (explicit_iff hr ht hd done)


theorem outside_nine (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1)) (ne : t≠9) :
    Eventual r d ↔ rule r t :=
  (eventual_iff hr).trans (explicit_iff hr ht hd (by unfold remaining;omega))

theorem bands (h : (81≤r ∧ r≤116) ∨ (193≤r ∧ r≤237)) (ht : 1≤t) (hd : d=t*(3*r-1)) :
    Eventual r d ↔ t≤9 := by
  rw [eventual_iff (by omega : 2≤r),
    explicit_iff (by omega) ht hd (by unfold remaining;omega)]
  unfold rule
  omega

theorem exact_reduction :
    (∀ r t d : ℕ, 2≤r → 1≤t → d=t*(3*r-1) → (Eventual r d ↔ rule r t)) ↔
    (∀ r : ℕ, 42≤r → r≤80 → Eventual r (9*(3*r-1))) ∧
    (∀ r : ℕ, 117≤r → r≤192 → Eventual r (9*(3*r-1))) ∧
    (∀ r : ℕ, 238≤r → r≤455 → Eventual r (9*(3*r-1))) := by
  rw [Wide.exact_reduction]
  constructor
  · exact fun ⟨_,m,n⟩ => ⟨fun r l h => m r l (by omega),
      fun r l h => m r (by omega) h,fun r l h => n r (by omega) h⟩
  rintro ⟨s,m,n⟩
  refine ⟨fun _ l _ => (eventual_iff (by omega)).mpr (eight (by omega) rfl),?_,?_⟩
  · intro r l h
    by_cases e : r≤80
    · exact s r l e
    by_cases k : 117≤r
    · exact m r k h
    exact (eventual_iff (by omega)).mpr (rime (by omega) (by omega) rfl)
  intro r l h
  by_cases k : 238≤r
  · exact n r k h
  exact (eventual_iff (by omega)).mpr (blocks l (by omega) rfl)

theorem inventory :
    ((List.range 456).filter (fun i => decide (remaining i 8))).length = 0 ∧
    ((List.range 456).filter (fun i => decide (remaining i 9))).length = 333 ∧
    ((List.range 456).filter (fun i => decide
      (Wide.remaining i 8 ∧ ¬remaining i 8))).length = 40 ∧
    ((List.range 456).filter (fun i => decide
      (Wide.remaining i 9 ∧ ¬remaining i 9))).length = 66 ∧
    6906875-333=6906542 := by decide +kernel

theorem bounded (h : remaining r t) : t=9 ∧ 42≤r ∧ r≤455 := by
  unfold remaining at h
  omega
end E612.Odd.Fan
