import Odd.WeaveRows
import Odd.VaryTest

/-! Apply a boundary comparison in either direction. Cap the bonus by
the reserve at the actual position of the cut. -/
namespace E612.Odd.Weave.Rated
open Adaptive Hex
open Vary (Tariff)
set_option maxHeartbeats 2500000
variable {ρ : Plan} {M : Tariff} {F : Book} {d : Data} {j l h v w x y z : ℕ}

def rates (ρ : Plan) (M : Tariff) (F : Book) : Rates := ⟨ρ.s,M.credit,F,ρ.reach⟩

def Fits (ρ : Plan) (M : Tariff) (F : Book) : Prop := FeeOK (rates ρ M F) ∧
  ∀ q : Fin 36, 1 ≤ q.val → q.val ≠ ρ.s.t →
     (fee (rates ρ M F) q.val:ℤ) = M.toll q.val ∧ 1 ≤ Reserve.rate ρ q.val
instance (ρ : Plan) (M : Tariff) (F : Book) : Decidable (Fits ρ M F) := by unfold Fits; infer_instance

theorem spend (fit : Fits ρ M F) (hw : 1 ≤ w) (hw' : w < 36) (dif : w ≠ ρ.s.t)
    (h : floorRoom d x y z w ≤ v) :
    (fee (rates ρ M F) w:ℤ) + Bonus (rates ρ M F) d x y z w + v ≤ M.toll w + Reserve.rate ρ w*v := by
  obtain ⟨f,r⟩ := fit.2 ⟨w,hw'⟩ hw dif
  change (fee (rates ρ M F) w:ℤ) = M.toll w at f
  change 1 ≤ Reserve.rate ρ w at r
  unfold Reserve.rate at r ⊢
  change 1 ≤ (↑(radius (rates ρ M F) / ρ.s.distance w):ℤ) at r
  unfold Bonus gain
  simp only [radius,rates] at r f ⊢
  rw [f,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ ρ.reach / ρ.s.distance w),Nat.cast_one]
  have k := mul_le_mul_of_nonneg_left (show (floorRoom d x y z w:ℤ) ≤ v by exact_mod_cast h)
    (show (0:ℤ) ≤ ↑(ρ.reach / ρ.s.distance w)-1 by omega)
  rw [sub_mul _ _ (v:ℤ),one_mul] at k
  omega

def price (ρ : Plan) (x w : ℕ) : ℤ := ((w:ℤ)-ρ.s.t)*rise x

theorem move (sz : Sound (rates ρ M F)) (fit : Fits ρ M F) (hj : j ≤ 2848)
    (rowok : row (rates ρ M F) d j = true) (hl : l < stop j) (hh : h < stop j)
    (hw : 1 ≤ w) (hw' : w < 36) (dif : w ≠ ρ.s.t) (act : j ≤ Joint.single ρ.s w)
    (direct : if ρ.s.t < w then l ≤ v ∧ v ≤ h ∧ h ≤ l+2 else h ≤ v ∧ v ≤ l ∧ l ≤ h+2)
    (samepos : (offer (cell d j l) w:ℤ) + M.credit w + room d (cell d j l) w ≤
      fees (cell d j l) w + price ρ (cell d j l) w) :
    (offer (cell d j l) w:ℤ) + M.credit w - fees (cell d j h) w +
      room d (cell d j v) w - (M.toll w + Reserve.rate ρ w*room d (cell d j v) w)
       ≤ min (price ρ (cell d j l) w) (price ρ (cell d j h) w) := by
  have simple : cell d j l = cell d j h →
      (offer (cell d j l) w:ℤ) + M.credit w - fees (cell d j h) w +
        room d (cell d j v) w - (M.toll w + Reserve.rate ρ w*room d (cell d j v) w)
         ≤ min (price ρ (cell d j l) w) (price ρ (cell d j h) w) := by
    intro e
    rw [← e,min_self]
    have f : (fee (rates ρ M F) w:ℤ) = M.toll w := (fit.2 ⟨w,hw'⟩ hw dif).1
    have r : 1 ≤ Reserve.rate ρ w := (fit.2 ⟨w,hw'⟩ hw dif).2
    have := mul_le_mul_of_nonneg_right r (Int.natCast_nonneg (room d (cell d j v) w))
    rw [one_mul] at this
    omega
  split at direct
  next pos =>
    rcases spans sz fit.1 hj rowok hh direct.1 direct.2.1 direct.2.2 with e | ⟨y,u,r⟩
    · exact simple e
    have c := (u w hw hw' act).1 pos
    dsimp only at c
    have p := spend fit hw hw' dif (r w)
    simp only [price,rates] at c p ⊢
    omega
  next neg =>
    rcases spans sz fit.1 hj rowok hl direct.1 direct.2.1 direct.2.2 with e | ⟨y,u,r⟩
    · exact simple e.symm
    have c := (u w hw hw' act).2 (by change w < ρ.s.t; omega)
    dsimp only at c
    have p := spend fit hw hw' dif (r w)
    rw [min_comm]
    simp only [price,rates] at c p ⊢
    omega
end E612.Odd.Weave.Rated
