import Odd.HalfEdge

/-! An exit from the simplex must first traverse the part of the segment
where the initial layer still has nonnegative barycentric coordinate.
Charge that part at the minimum of the two incident rises. -/
namespace E612.Odd.Mesh.Lip
open Grid Half
variable {p : Params} {T : Data p}
set_option maxHeartbeats 2500000

def localRise (T : Data p) (j : ℕ) :=
  let b := 2*(p.n-1-j)
  min (T.rise j (b-1)) (T.rise j b)

def test (T : Data p) :=
  ∀ l : Fin (2*p.n), ∀ u : Fin p.cap,
    3*p.n*T.g 0 l.val (u.val+1) ≤ 6*p.n*depth p*p.low +
      ((3+p.h)*p.n-1)*(localRise T (l.val/2)-p.low)

instance (T : Data p) : Decidable (test T) := by unfold test; infer_instance

theorem border_pay (g : T.GridOK) (bd : test T) (hp : Geometry p) {m x y v : ℤ}
    (hm : 0 < m) (dx : 0 < x%m) (lx : 0 < x) (ly : 0 < y)
    (left : x+y < m*p.n) (low : 1 ≤ v) (high : v ≤ p.cap) (small : x ≤ m) :
    3*(p.n:ℤ)*charge T m x y v ≤ 6*p.n*depth p*p.low +
      ((3+(p.h:ℤ))*p.n-1)*((localRise T (y/m).toNat:ℤ)-p.low) := by
  have e : x < m := by
    rcases small.eq_or_lt with z|z
    · rw [z,Int.emod_self] at dx
      omega
    exact z
  have row : x/m = 0 := Int.ediv_eq_zero_of_lt lx.le e
  obtain ⟨_,_,hl,hl'⟩ := region (p:=p) hm lx.le ly.le left
  rw [charge,ite_eq_left left,row,Data.G]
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

theorem bound_local (g : T.GridOK) (hp : Geometry p) {j l : ℤ}
    (hj : 0 ≤ j) (hj' : j < p.n) (hl : 0 ≤ l)
    (a : 2*((p.n:ℤ)-1-j)-1 ≤ l) (b : l ≤ 2*((p.n:ℤ)-1-j)) :
    (localRise T j.toNat:ℤ) ≤ p.den + slope T.P j l := by
  let v := 2*(p.n-1-j.toNat)
  have h : l.toNat = v-1 ∨ l.toNat = v := by unfold v; omega
  have le : localRise T j.toNat ≤ T.rise j.toNat l.toNat := by
    unfold localRise
    rcases h with h | h <;> rw [h]
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hh : (localRise T j.toNat:ℤ) ≤ T.rise j.toNat l.toNat := by exact_mod_cast le
  rwa [g.rise_eq hp.1,Int.toNat_of_nonneg hj,Int.toNat_of_nonneg hl] at hh

end E612.Odd.Mesh.Lip
