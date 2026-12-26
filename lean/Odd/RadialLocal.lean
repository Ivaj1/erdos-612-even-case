import Odd.Radial8
import Odd.Radial9
import Odd.RadialRegions

/-! The proposed reciprocal correction from v25 and a shorter obstruction.
The extremal ranks are taken on the actual fibre of each contact. -/
namespace E612.Odd.Radial
open Port Finset
set_option maxHeartbeats 5000000
set_option Elab.async false

noncomputable def trial (r : ℕ) : ℝ := -(1 / (40 * (r:ℝ)))

theorem increasing {i j : ℕ} (pos : 0 < i) (ord : i ≤ j) : trial i ≤ trial j := by
  have p : (0:ℝ) < i := by exact_mod_cast pos
  have le : (i:ℝ) ≤ j := by exact_mod_cast ord
  exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (by linarith))

def Ends (A : Rate) (g : ℕ → ℝ) (L H t : ℕ) :=
  ∀ a b c r, Extreme L H t a b c r → Pays H t (adjust H t A g r) a b c

theorem ends_iff {L H t : ℕ} (pos : 0 < L) (A : Rate) {g : ℕ → ℝ}
    (inc : ∀ {i j : ℕ}, 0 < i → i ≤ j → g i ≤ g j) :
    Ends A g L H t ↔ ∀ r, L≤r → r≤H → Port.Good H r t (adjust H t A g r) := by
  classical
  constructor
  · intro test r lo hi a b c e
    let S := (range (H+1)).filter (On L H t a b c)
    have mem (u) : u ∈ S ↔ On L H t a b c u := by
      simp only [S,mem_range,mem_filter]
      exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le h.2.1,h⟩⟩
    have hr := (mem _).mpr ⟨lo,e⟩
    have ne : S.Nonempty := ⟨r,hr⟩
    have p := (mem _).mp (min'_mem S ne)
    have q := (mem _).mp (max'_mem S ne)
    have left := test a b c _ ⟨p,.inl fun u h => min'_le S _ ((mem u).mpr h)⟩
    have right := test a b c _ ⟨q,.inr fun u h => le_max' S _ ((mem u).mpr h)⟩
    unfold Pays adjust at left right ⊢
    rcases le_total (phi H t a b : ℝ) (phi H t b c : ℝ) with h|h
    · have s := inc (pos.trans_le p.1) (min'_le S r hr)
      linarith only [left,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr s)]
    have s := inc (pos.trans_le lo) (le_max' S r hr)
    linarith only [right,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr s)]
  exact fun h a b c r x => h r x.1.1 x.1.2.1 _ _ _ x.1.2

theorem no_trial8 (A : Rate) : ¬Ends A trial 46 85 8 :=
  fun h => no_base8 A trial ((ends_iff (L:=46) (H:=85) (t:=8) (by decide) A increasing).mp h)

theorem no_trial9 (A : Rate) : ¬Ends A trial 42 192 9 :=
  fun h => no_base9 A trial ((ends_iff (L:=42) (H:=192) (t:=9) (by decide) A increasing).mp h)

/-- Translate only the reference origin, retaining the actual rank of
each step. Check positivity, all three contacts and all balances again. -/
def lower (a : Letter) : Letter := (a.1-9*(192-56),a.2)

def local9 := rows9.map fun u =>
  Row.mk u.weight (lower u.first) (u.steps.map fun e => (e.1,lower e.2))

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem cert56 : witness 42 56 9 local9 = true := by decide +kernel

theorem no_flux56 (P : Sector.Family)
    (h : ∀ r, 42≤r → r≤56 → Port.Good 56 r 9 (P r)) (A : Rate) (g : ℕ → ℝ) :
    ¬Fits 42 56 9 P A g :=
  excludes (by decide) cert56 h

theorem no_base56 (A : Rate) (g : ℕ → ℝ) :
    ¬(∀ r, 42≤r → r≤56 → Port.Good 56 r 9 (adjust 56 9 A g r)) := by
  intro h
  exact no_flux56 _ h A g (adjusts _ _ _ _ _)

end E612.Odd.Radial
