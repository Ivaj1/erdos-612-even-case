import Odd.Tiles
import Odd.WidthCheck

/-! An obstruction to extending the block proof just by increasing
the allowed length. A strictly decreasing label rules out every
closed partition into affordable pieces, even after repetition. -/
namespace E612.Odd.Discharge
open Scalar Finset

inductive Partition (r t K : ℕ) (a u : ℕ → ℕ) : ℕ → ℕ → Prop where
  | nil (i : ℕ) : Partition r t K a u i 0
  | cons {i k l : ℕ} (pos : 0 < k) (le : k ≤ K) (ok : Pays r t a u i k 0)
      (tail : Partition r t K a u (i+k) l) : Partition r t K a u i (k+l)

variable {r t d n K i l : ℕ} {a u F : ℕ → ℕ}

theorem Tiling.partition (b : Band r t d) (h : Word (2*r) d n a u)
    (w : Tiling r t a u i l 0) (hK : 3 ≤ K) : Partition r t K a u i l := by
  generalize e : 0 = j at w
  induction w with
  | nil i => exact .nil i
  | wide g _ ih => exact .cons (by decide) (by omega) (Discharge.wide b h _ g) (ih e)
  | triple g _ ih => exact .cons (by decide) hK (three_paid b h _ g) (ih e)
  | skip _ _ => omega

/-- At most b of the pieces can be taken without checking their cost. -/
inductive Pieces (r t K : ℕ) (a u : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop where
  | nil (i : ℕ) : Pieces r t K a u i 0 0
  | pass {i k l b : ℕ} (pos : 0 < k) (le : k ≤ K) (ok : Pays r t a u i k 0)
      (tail : Pieces r t K a u (i+k) l b) : Pieces r t K a u i (k+l) b
  | exception {i k l b : ℕ} (pos : 0 < k) (le : k ≤ K)
      (tail : Pieces r t K a u (i+k) l b) : Pieces r t K a u i (k+l) (b+1)

theorem Tiling.pieces {j : ℕ} (b : Band r t d) (h : Word (2*r) d n a u)
    (w : Tiling r t a u i l j) (hK : 3 ≤ K) : Pieces r t K a u i l j := by
  induction w with
  | nil i => exact .nil i
  | wide g _ ih => exact .pass (by decide) (by omega) (Discharge.wide b h _ g) ih
  | triple g _ ih => exact .pass (by decide) hK (three_paid b h _ g) ih
  | @skip i k j _ ih =>
    rw [add_comm 1 j]
    exact .exception (k:=1) (by decide) (by omega) ih

structure Descends (r t K n : ℕ) (a u F : ℕ → ℕ) : Prop where
  periodic : Function.Periodic F n
  drop : ∀ i k, 0 < k → k ≤ K → Pays r t a u i k 0 → F (i+k)+k ≤ F i

theorem Descends.cost (h : Descends r t K n a u F) (w : Partition r t K a u i l) :
    F (i+l)+l ≤ F i := by
  induction w with
  | nil i => simp
  | @cons i k l pos le ok _ ih =>
    rw [← add_assoc i k l]
    have := h.drop i k pos le ok
    omega

theorem Descends.blocked (h : Descends r t K n a u F) (hn : 0 < n) (i m : ℕ) (hm : 0 < m) :
    ¬Partition r t K a u i (m*n) := by
  intro part
  have e := h.cost part
  have p : Function.Periodic F (m*n) := by simpa using h.periodic.nat_mul m
  rw [p i] at e
  have := Nat.mul_pos hm hn
  omega

theorem Descends.price {b : ℕ} (h : Descends r t K n a u F)
    (cap : ∀ i, F i+K ≤ 2*n) (w : Pieces r t K a u i l b) :
    F (i+l)+l ≤ F i + 2*n*b := by
  induction w with
  | nil i => simp
  | @pass i k l b pos le ok _ ih =>
    rw [← add_assoc i k l]
    have := h.drop i k pos le ok
    omega
  | @exception i k l b _ le _ ih =>
    rw [← add_assoc i k l, Nat.mul_succ]
    have := cap (i+k)
    omega

theorem Descends.linear (h : Descends r t K n a u F)
    (cap : ∀ i, F i+K ≤ 2*n) (hn : 0 < n) (i m b : ℕ)
    (w : Pieces r t K a u i (m*n) b) : m ≤ 2*b := by
  have e := h.price cap w
  have p : Function.Periodic F (m*n) := by simpa using h.periodic.nat_mul m
  rw [p i,mul_right_comm 2] at e
  exact Nat.le_of_mul_le_mul_right (by omega : m*n ≤ 2*b*n) hn

theorem pays_mod (h : Word (2*r) d n a u) (k : ℕ) (w : Pays r t a u i k 0) :
    Pays r t a u (i%n) k 0 := by
  have qa (j : ℕ) : a (i%n+j)=a (i+j) := by
    rw [← periodic_mod h.pa (i%n+j),Nat.mod_add_mod,periodic_mod h.pa]
  have qu (j : ℕ) : u (i%n+j)=u (i+j) := by
    rw [← periodic_mod h.pu (i%n+j),Nat.mod_add_mod,periodic_mod h.pu]
  unfold Pays at *
  simpa only [add_assoc,qa,qu,periodic_mod h.pa] using w

namespace Barrier

def gate (r t : ℕ) (a u F : ℕ → ℕ) (i j : ℕ) :=
  let k := j+1
  Nat.ble (F (i+k)+k) (F i) ||
    Nat.ble (1000*(Ribbon.total (fun b => u (i+1+b)) k)+credit r (a (i+1))+credit r (a (i+k))+1)
      (1000*t*k+credit r (a (i+k+1))+credit r (a i))

def check (r t K n z f : ℕ) :=
  let d := t*(3*r-1)
  let a := unpack 16 n z
  let u := excess d n a
  let F := unpack 16 n f
  Nat.ble 1 n && Ribbon.all (checkAt (2*r) d n a) n &&
    Nat.ble (r*t*n+1) (Ribbon.total a n) &&
    Ribbon.all (fun i => Nat.ble (F i+K) (2*n) && Ribbon.all (gate r t a u F i) K) n

def Stops (r t K n : ℕ) := ∃ a u, Word (2*r) (t*(3*r-1)) n a u ∧
    listOK (2*r) (t*(3*r-1)) n a ∧ r*t*n < ∑ j ∈ range n, a j ∧
    (∀ i m, 0 < m → ¬Partition r t K a u i (m*n)) ∧
    ∀ i m b, Pieces r t K a u i (m*n) b → m ≤ 2*b

theorem sound {z f : ℕ} (ok : check r t K n z f = true) : Stops r t K n := by
  let d := t*(3*r-1)
  let a := unpack 16 n z
  let u := excess d n a
  let F := unpack 16 n f
  have pa : Function.Periodic a n := periodic _ _ _
  have pf : Function.Periodic F n := periodic _ _ _
  simp only [check,Bool.and_eq_true,Nat.ble_eq,all_iff,Ribbon.sum_total] at ok
  obtain ⟨⟨⟨hn,good⟩,positive⟩,all⟩ := ok
  have list : listOK (2*r) d n a := by
    simp only [checkAt,Bool.and_eq_true,Nat.ble_eq,and_assoc] at good
    exact good
  have w : Word (2*r) d n a u := (list_iff hn pa).mp list
  have cert : Descends r t K n a u F := by
    refine ⟨pf,?_⟩
    intro i k hp hk v
    cases k with
    | zero => omega
    | succ j =>
      have q := (all (i%n) (Nat.mod_lt _ hn)).2 j (by omega)
      change gate r t a u F (i%n) j = true at q
      simp only [gate,Bool.or_eq_true,Nat.ble_eq,Ribbon.sum_total] at q
      have w' := pays_mod w _ v
      rw [← periodic_mod pf (i%n+(j+1)),Nat.mod_add_mod,periodic_mod pf,periodic_mod pf] at q
      unfold Pays at w'
      omega
  have cap (i : ℕ) : F i+K ≤ 2*n := by
    rw [← periodic_mod pf i]
    exact (all (i%n) (Nat.mod_lt _ hn)).1
  exact ⟨a,u,w,list,positive,cert.blocked hn,cert.linear cap hn⟩

end Barrier
end E612.Odd.Discharge
