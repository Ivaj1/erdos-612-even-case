import OddScalar
import Odd.Restricted
import Odd.Seam
import Odd.NegativeRun
import Odd.Barriers

/-! Part (ii). The unresolved parameter set is unchanged. Discharging
restricts possible negative words in each of the five remaining columns. -/
namespace E612.Odd.Discharge
open Scalar Progress Phase
variable {r t d : ℕ}

theorem original (b : Band r t d) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔
    ¬∃ n a, Residual r t d n a := by
  change Claim r d ↔ _
  rw [← exact_iff b, not_not]

theorem asymptotic (b : Band r t d) :
    Eventual r d ↔ ¬∃ n a, Residual r t d n a := by
  have hr : 2 ≤ r := le_trans (by decide) b.rank
  have hm : 3*r-1 ∣ d := b.degree ▸ dvd_mul_left _ _
  have hd : 2 ≤ d := by
    have ht := b.bot
    rw [b.degree]
    exact le_trans (show 2 ≤ 3*r-1 by omega) (Nat.le_mul_of_pos_left _ (by omega))
  rw [Scalar.eventual hr hd hm,← exact_iff b,not_not]
  rw [b.degree,Nat.mul_div_cancel _ (show 0 < 3*r-1 by omega),Scalar.solve_iff hr
    (lt_of_lt_of_le (by decide) b.bot)]

/-- Only a first failing rank needs to meet both the discharging
conditions and the old obstructions to changing rank. -/
def First (r t : ℕ) :=
  let d := t*(3*r-1)
  waiting r t ∧ ∃ n a, Residual r t d n a ∧
    ∀ s, 2 ≤ s → (s < r ∨ stop t ≤ s) → ∀ m, Function.Periodic m (3*n) →
      ¬project d (2*s) (t*(3*s-1)) a (excess d n a) m

theorem refilter : First r t ↔ Scalar.obstruction r t := by
  constructor
  · rintro ⟨p,n,a,h,o⟩
    exact ⟨p,n,a,h.original,o⟩
  rintro ⟨p,n,a,h,o⟩
  obtain ⟨hr,_,ht,top⟩ := waiting_bounds p
  have b : Band r t (t*(3*r-1)) := ⟨hr,ht,top,rfl⟩
  refine ⟨p,n,a,?_,o⟩
  exact ⟨h,necessary b h.word h.bad,drop b h.word.triple (h.bad.triple h.word.pa),
      restrictions b h.word h.bad,zeroFree b h.word h.bad⟩

theorem remaining :
    (∀ r t : ℕ, 2 ≤ r → 0 < t → (Claim r (t*(3*r-1)) ↔ rule r t)) ↔
      ¬∃ r t, First r t := by
  simp only [refilter,Scalar.remaining]

open Finset
variable {n i k l K j m : ℕ} {a u : ℕ → ℕ}

theorem Partition.paid (h : Partition r t K a u i l) : Pays r t a u i l 0 := by
  induction h with
  | nil i => simp [Pays]
  | cons _ _ e _ ih => exact e.append ih

theorem skip_chunk (b : Band r t d) (h : Word (2*r) d n a u)
    (i : ℕ) (hk : k ≤ K) : Pays r t a u i k K := by
  have w (j : ℕ) : Tiling r t a u i j j := by
    induction j generalizing i with
    | zero => exact .nil _
    | succ j ih =>
      rw [add_comm j 1]
      exact .skip (ih _)
  have e := tiles b h (w k)
  unfold Pays at e ⊢
  exact e.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)

theorem Pieces.paid (b : Band r t d) (h : Word (2*r) d n a u)
    (w : Pieces r t K a u i l j) : Pays r t a u i l (K*j) := by
  induction w with
  | nil i => simp [Pays]
  | pass _ _ e _ ih => simpa only [zero_add] using e.append ih
  | @exception i k l j _ hk _ ih =>
    rw [Nat.mul_succ,add_comm (K*j)]
    exact (skip_chunk b h _ hk).append ih

theorem repeated (b : Band r t d) (h : Word (2*r) d n a u)
    (w : Pieces r t K a u i (m*n) j) :
    12*(r*t*n)*m ≤ 12*(∑ v ∈ range n, a v)*m + 5*(r*t)*(K*j) := by
  have e := w.paid b h
  have pa : Function.Periodic a (m*n) := by simpa using h.pa.nat_mul m
  have sum (l : ℕ) : (∑ v ∈ range (l*n), u (i+1+v)) = l*(∑ v ∈ range n, u v) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, sum_range_add,ih,Nat.succ_mul]
      simp only [← add_assoc,rotate_total u h.pu]
  unfold Pays tax at e
  rw [sum,show i+m*n+1=i+1+m*n by omega,pa (i+1),pa i] at e
  linarith only [e,congrArg (· * m) h.total,congrArg (· * (n*m)) b.total]

theorem bounded (b : Band r t d) (h : Word (2*r) d n a u) (K B : ℕ)
    (w : ∀ m : ℕ, 0 < m → ∃ i j, j ≤ B ∧ Pieces r t K a u i (m*n) j) :
    r*t*n ≤ ∑ v ∈ range n, a v := by
  by_contra! bad
  let m := 5*(r*t)*(K*B)+1
  have pos : 0 < m := Nat.succ_pos _
  obtain ⟨i,j,le,hp⟩ := w m pos
  have e := repeated b h hp
  have hi : 5*(r*t)*(K*j) < m :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left K le))
  have gap := Nat.mul_le_mul_right m (show 12*(∑ v ∈ range n, a v)+1 ≤ 12*(r*t*n) by omega)
  rw [add_mul,one_mul] at gap
  omega

end E612.Odd.Discharge
