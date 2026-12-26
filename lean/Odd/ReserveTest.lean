import Odd.ReserveClaim
import Odd.LinkTest

/-! Finite data criterion. The reserve witness is indexed by a fine
triangle and a target excess. Only the corrections enter the potential. -/
namespace E612.Odd.Reserve
open Hex Mesh Grid
open Link (Codes read toll Funded)
open Joint (Sheet)
variable {ρ : Plan}

def extra (R : Codes) : Extra := fun j l w => R j.toNat l.toNat w

def Cell (ρ : Plan) (T : Sheet ρ.s) (A R : Codes) (j l u : ℤ) (w : ℕ) : Prop :=
  let B := read ρ A
  let D := B (ix ρ.s.params j l) (2*j+l%2) u + ρ.s.credit w
  let cost (h : ℤ) := ((w:ℤ)-ρ.s.t)*(65536+slope T.P j h)
  let atIndex (a : Fin 3) := l + orient (up ρ w) a.val
  D-B j l w + extra R j l w ≤ cost l ∧
    ∀ a b : Fin 3, let h := atIndex a
                   let v := atIndex b
                   w ≠ ρ.s.t → 0 ≤ h → h < 5695-2*j → b.val ≤ a.val →
                   D-B j h w + extra R j v w - (toll ρ w + rate ρ w*extra R j v w) ≤
                     min (cost l) (cost h)

def Valid (ρ : Plan) (T : Sheet ρ.s) (A R : Codes) : Prop :=
  ∀ j : Fin 2848, ∀ l : Fin 5695, (l.val:ℤ) < 5695-2*(j.val:ℤ) →
    ∀ u : Fin 37, 1 ≤ u.val → ∀ w : Fin 36, 1 ≤ w.val →
      Joint.admits ρ.s j.val l.val u.val w.val → Cell ρ T A R j.val l.val u.val w.val

set_option synthInstance.maxSize 8192 in
instance (ρ : Plan) (T : Sheet ρ.s) (A R : Codes) : Decidable (Valid ρ T A R) := by
  unfold Valid Cell Joint.admits
  dsimp only
  infer_instance

variable {T : Sheet ρ.s} {A R : Codes}
theorem active (ok : Valid ρ T A R) {j l u : ℤ} {w : ℕ}
    (hj : 0 ≤ j) (hj' : j < 2848) (hl : 0 ≤ l) (hl' : l < 5695-2*j)
    (hu : 1 ≤ u) (hu' : u ≤ 36) (hw : 1 ≤ w) (hw' : w < 36)
    (adm : Joint.admits ρ.s j l u w) : Cell ρ T A R j l u w := by
  have z := ok ⟨j.toNat,by omega⟩ ⟨l.toNat,by omega⟩ (by dsimp; omega)
    ⟨u.toNat,by omega⟩ (by dsimp; omega) ⟨w,hw'⟩ hw
  simp only [Int.toNat_of_nonneg hj,Int.toNat_of_nonneg hl,Int.toNat_of_nonneg (by omega : 0 ≤ u)] at z
  exact z adm

def replace (ok : Valid ρ T A R) : Sheet ρ.s where
  P := T.P
  P_bounds := T.P_bounds
  slope := T.slope
  cyclic := T.cyclic
  G := read ρ A
  G_bounds := by
    intros
    unfold Link.read
    exact ⟨by positivity, by exact_mod_cast min_le_left _ _⟩
  transfer := by
    intro j l u w hj hj' hl hl' hu hu' hw hw' h
    have a := (active ok hj hj' hl hl' hu hu' hw hw' h).1
    rw [sub_add_eq_add_sub]
    exact le_trans (le_add_of_nonneg_right (Int.natCast_nonneg _)) a

theorem funded (ok : Valid ρ T A R) : Fund ρ (replace ok) (extra R) := by
  intro j l u w hj hj' hl hl' hu hu' hw hw' adm
  have z := active ok hj hj' hl hl' hu hu' hw hw' adm
  dsimp only
  constructor
  · rw [sub_add_eq_add_sub]
    exact z.1
  intro h v dif hh hh' ha hb hc
  let a := (orient (up ρ w) h - orient (up ρ w) l).toNat
  let b := (orient (up ρ w) v - orient (up ρ w) l).toNat
  have he : l+orient (up ρ w) a = h := by
    unfold a orient at *
    split <;> split_ifs at * <;> omega
  have ve : l+orient (up ρ w) b = v := by
    unfold b orient at *
    split <;> split_ifs at * <;> omega
  have p := z.2 ⟨a,by unfold a;omega⟩ ⟨b,by unfold b;omega⟩
  dsimp only at p
  rw [he,ve] at p
  rw [sub_add_eq_add_sub]
  exact p dif hh hh' (by unfold a b;omega)

theorem graph (hp : Safe ρ) (paid : Link.Funded ρ) (ok : Valid ρ T A R) {r : ℕ} (hr : ρ.rank ≤ r) :
    Claim r (ρ.s.t*(3*r-1)) :=
  verified hp paid (replace ok) (funded ok) hr

end E612.Odd.Reserve
