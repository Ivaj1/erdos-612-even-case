import Odd.LinkClaim

/-! A finite check on the full triangular index set. A witness consists
only of new corrections. The base surface and all unbounded facts about
it can be reused unchanged from a previously checked chart. -/
namespace E612.Odd.Link
open Hex Mesh Grid
open Joint (Sheet)
variable {ρ : Plan}
abbrev Codes := ℕ → ℕ → ℕ → ℕ

def read (ρ : Plan) (A : Codes) (j l u : ℤ) : ℤ :=
  min ρ.s.budget (A j.toNat l.toNat u.toNat)

def Cell (ρ : Plan) (T : Sheet ρ.s) (A : Codes) (j l u : ℤ) (w : ℕ) : Prop :=
  let B := read ρ A
  let D := B (ix ρ.s.params j l) (2*j+l%2) u + ρ.s.credit w
  let cost (h : ℤ) := ((w:ℤ)-ρ.s.t)*(65536+slope T.P j h)
  D-B j l w ≤ cost l ∧
    ∀ a : Fin 3, let h := l + orient (up ρ w) a.val
                 w ≠ ρ.s.t → 0 ≤ h → h < 5695-2*j →
                 D-B j h w-toll ρ w ≤ min (cost l) (cost h)

def Valid (ρ : Plan) (T : Sheet ρ.s) (A : Codes) : Prop :=
  ∀ j : Fin 2848, ∀ l : Fin 5695, (l.val:ℤ) < 5695-2*(j.val:ℤ) →
    ∀ u : Fin 37, 1 ≤ u.val → ∀ w : Fin 36, 1 ≤ w.val →
      Joint.admits ρ.s j.val l.val u.val w.val → Cell ρ T A j.val l.val u.val w.val

set_option synthInstance.maxSize 8192 in
instance (ρ : Plan) (T : Sheet ρ.s) (A : Codes) : Decidable (Valid ρ T A) := by
  unfold Valid Cell Joint.admits
  dsimp only
  infer_instance

variable {T : Sheet ρ.s} {A : Codes}

theorem active (ok : Valid ρ T A) {j l u : ℤ} {w : ℕ}
    (hj : 0 ≤ j) (hj' : j < 2848) (hl : 0 ≤ l) (hl' : l < 5695-2*j)
    (hu : 1 ≤ u) (hu' : u ≤ 36) (hw : 1 ≤ w) (hw' : w < 36)
    (adm : Joint.admits ρ.s j l u w) : Cell ρ T A j l u w := by
  have z := ok ⟨j.toNat,by omega⟩ ⟨l.toNat,by omega⟩ (by dsimp; omega)
    ⟨u.toNat,by omega⟩ (by dsimp; omega) ⟨w,hw'⟩ hw
  simp only [Int.toNat_of_nonneg hj,Int.toNat_of_nonneg hl,Int.toNat_of_nonneg (by omega : 0 ≤ u)] at z
  exact z adm

def replace (ok : Valid ρ T A) : Sheet ρ.s where
  P := T.P
  P_bounds := T.P_bounds
  slope := T.slope
  cyclic := T.cyclic
  G := read ρ A
  G_bounds := by
    intros
    unfold read
    exact ⟨by positivity, by exact_mod_cast min_le_left _ _⟩
  transfer := by
    intro j l u w hj hj' hl hl' hu hu' hw hw' h
    have a := (active ok hj hj' hl hl' hu hu' hw hw' h).1
    rw [sub_add_eq_add_sub]
    exact a

theorem linked (ok : Valid ρ T A) : Linked ρ (replace ok) := by
  intro j l h u w hj hj' hl hl' hh hh' ha hb hu hu' hw hw' dif adm
  let a := (orient (up ρ w) h - orient (up ρ w) l).toNat
  have eq : l+orient (up ρ w) a = h := by
    unfold a orient at *
    split <;> split_ifs at * <;> omega
  have z := (active ok hj hj' hl hl' hu hu' hw hw' adm).2 ⟨a,by unfold a;omega⟩
  dsimp only at z
  rw [eq] at z
  rw [sub_add_eq_add_sub]
  exact z dif hh hh'

theorem graph (hp : Safe ρ) (paid : Funded ρ) (ok : Valid ρ T A) {r : ℕ} (hr : ρ.rank ≤ r) :
    Claim r (ρ.s.t*(3*r-1)) :=
  verified hp paid (replace ok) (linked ok) hr

end E612.Odd.Link
