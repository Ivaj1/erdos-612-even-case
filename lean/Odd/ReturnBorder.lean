import Odd.LipBorder

/-! Two-sided boundary accounting. Pay for the positive width before
an exit and for the positive width after a return. The common exterior
charge X can exceed the crude minimum cost of one crossing. -/
namespace E612.Odd.Mesh.Return
open Grid Half
open Lip (localRise bound_local)
variable {p : Params} {T : Data p} {X d : ℕ}
set_option maxHeartbeats 2500000

def price (T : Data p) (X : ℕ) (m x y u : ℤ) : ℤ :=
  if x+y < m*p.n then T.G (x/m) (idx m x y) u else X

def potential (T : Data p) (X r c e u : ℕ) :=
  height T.P (unit p r) (pos p c) (pos p e) +
  3*(p.n:ℤ)*price T X (unit p r) (pos p c) (pos p e) (min p.cap u)

theorem bounds (T : Data p) (hX : X ≤ p.budget) (m x y u : ℤ) :
    0 ≤ price T X m x y u ∧ price T X m x y u ≤ p.budget := by
  unfold price
  split
  · exact T.G_bounds _ _ _
  · omega

def startRise (T : Data p) (j : ℕ) :=
  min (T.rise j 0) (T.rise j (min 1 (2*(p.n-1-j))))

def compatible (p : Params) (X d : ℕ) :=
  X ≤ p.budget ∧ X ≤ d*p.low ∧ p.budget ≤ X+d*p.low ∧
  3*p.n*(d-1) ≤ 9*p.t*p.rank+3*p.h

instance (p : Params) (X d : ℕ) : Decidable (compatible p X d) := by
  unfold compatible; infer_instance

def entryTest (T : Data p) (X : ℕ) :=
  ∀ j : Fin p.n, ∀ l : Fin 2, ∀ w : Fin p.cap,
    l.val < width p j.val → p.t+depth p ≤ w.val →
    3*p.n*X ≤ 3*p.n*(T.g j.val l.val w.val+(w.val-p.t)*p.low) +
      ((3+p.h)*p.n-1)*(startRise T j.val-p.low)

instance (T : Data p) (X : ℕ) : Decidable (entryTest T X) := by
  unfold entryTest; infer_instance

def exitTest (T : Data p) (X : ℕ) :=
  ∀ l : Fin (2*p.n), ∀ u : Fin p.cap,
    3*p.n*T.g 0 l.val (u.val+1) ≤ 3*p.n*(X+depth p*p.low) +
      ((3+p.h)*p.n-1)*(localRise T (l.val/2)-p.low)

instance (T : Data p) (X : ℕ) : Decidable (exitTest T X) := by unfold exitTest; infer_instance

theorem border_pay (g : T.GridOK) (bd : exitTest T X) (hp : Geometry p) {m x y v : ℤ}
    (hm : 0 < m) (dx : 0 < x%m) (lx : 0 < x) (ly : 0 < y)
    (left : x+y < m*p.n) (low : 1 ≤ v) (high : v ≤ p.cap) (small : x ≤ m) :
    3*(p.n:ℤ)*price T X m x y v ≤ 3*p.n*(X+depth p*p.low) +
      ((3+(p.h:ℤ))*p.n-1)*((localRise T (y/m).toNat:ℤ)-p.low) := by
  have e : x < m := by
    rcases small.eq_or_lt with z|z
    · rw [z,Int.emod_self] at dx
      omega
    exact z
  have row : x/m = 0 := Int.ediv_eq_zero_of_lt lx.le e
  obtain ⟨_,_,hl,hl'⟩ := region (p:=p) hm lx.le ly.le left
  rw [price,ite_eq_left left,row,Data.G]
  have le := bd ⟨(idx m x y).toNat,by omega⟩ ⟨v.toNat-1,by omega⟩
  dsimp only at le
  have hidx : (idx m x y).toNat / 2 = (y/m).toNat := by
    unfold idx
    split <;> omega
  rw [Nat.sub_add_cancel (by omega : 1 ≤ v.toNat), hidx] at le
  have hn := hp.1.1
  have nl : 1 ≤ (3+p.h)*p.n := Nat.mul_pos (by omega) (by omega)
  have lo (j k : ℕ) : p.low ≤ T.rise j k := by
    have h := g.gradient hp.1 j k
    rw [← g.rise_eq hp.1] at h
    exact_mod_cast h
  have h : p.low ≤ localRise T (y/m).toNat := le_min (lo _ _) (lo _ _)
  zify [nl,h] at le
  exact le

theorem entry_pay (g : T.GridOK) (bd : entryTest T X) (hp : Geometry p)
    {m y F : ℤ} {w : ℕ} (hw : p.t+depth p ≤ w) (hw' : w < p.cap)
    (hm : 0 < m) (ly : 0 < y) (lf : 0 < F) (right : y+F < m*p.n) (small : F < m) :
    3*(p.n:ℤ)*X ≤ 3*p.n*(price T X m y F w+((w:ℤ)-p.t)*p.low) +
      ((3+(p.h:ℤ))*p.n-1)*((startRise T (y/m).toNat:ℤ)-p.low) := by
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=p) hm ly.le lf.le right
  have row : F/m = 0 := Int.ediv_eq_zero_of_lt lf.le small
  have hi : idx m y F < 2 := by unfold idx; split <;> omega
  have le := bd ⟨(y/m).toNat,by omega⟩ ⟨(idx m y F).toNat,by omega⟩ ⟨w,hw'⟩
    (by unfold width; dsimp; omega) hw
  dsimp only at le
  have hn := hp.1.1
  have nl : 1 ≤ (3+p.h)*p.n := Nat.mul_pos (by omega) (by omega)
  have lo (j k : ℕ) : p.low ≤ T.rise j k := by
    have h := g.gradient hp.1 j k
    rw [← g.rise_eq hp.1] at h
    exact_mod_cast h
  have h : p.low ≤ startRise T (y/m).toNat := le_min (lo _ _) (lo _ _)
  zify [nl,h,show p.t ≤ w by omega] at le
  rw [price,ite_eq_left right,Data.G,Int.toNat_natCast]
  exact le

theorem entry_rise (g : T.GridOK) (hp : Geometry p) {j l : ℤ}
    (hj : 0 ≤ j) (hj' : j < p.n) (hl : 0 ≤ l) (a : l ≤ 1)
    (b : l ≤ 2*((p.n:ℤ)-1-j)) :
    (startRise T j.toNat:ℤ) ≤ p.den + slope T.P j l := by
  have h : l.toNat = 0 ∨ l.toNat = min 1 (2*(p.n-1-j.toNat)) := by omega
  have le : startRise T j.toNat ≤ T.rise j.toNat l.toNat := by
    unfold startRise
    rcases h with h | h <;> rw [h]
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hh : (startRise T j.toNat:ℤ) ≤ T.rise j.toNat l.toNat := by exact_mod_cast le
  rwa [g.rise_eq hp.1,Int.toNat_of_nonneg hj,Int.toNat_of_nonneg hl] at hh

end E612.Odd.Mesh.Return
