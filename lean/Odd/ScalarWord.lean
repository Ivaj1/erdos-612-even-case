import Odd.LoadCircuit
import Odd.ScalarPivot

/-! Exact characterization by a cyclic word of positive integers. Each
inequality uses only five successive widths, including wraparound. -/
namespace E612.Odd.Scalar
open Palette Finset
variable {r t d n k : ℕ} {a u : ℕ → ℕ}

structure Word (k d n : ℕ) (a u : ℕ → ℕ) : Prop where
  pos : 0 < n
  pa : Function.Periodic a n
  pu : Function.Periodic u n
  live : ∀ i, 0 < a i
  full : ∀ i, 0 < u i
  eq : ∀ i, a i + a (i+1) + a (i+2) = d+u (i+1)
  rule : ∀ i, Pivot k (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2))

def excess (d n : ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  a (i+(n-1)) + a i + a (i+1) - d

def failed (r t n : ℕ) (a : ℕ → ℕ) :=
  (∑ i ∈ range n, a i) < r*t*n

theorem Word.unique (h : Word k d n a u) : u = excess d n a := by
  funext i
  have p := h.pos
  have e := h.eq (i+(n-1))
  rw [show i+(n-1)+1=i+n by omega,show i+(n-1)+2=i+1+n by omega,
    h.pa i,h.pa (i+1),h.pu i] at e
  unfold excess
  omega

theorem Word.previous (h : Word k d n a u) (i : ℕ) :
    Pivot k (a (i+(n-1))) (a i) (a (i+1)) (u (i+(n-1))) (u i) (u (i+1)) := by
  have p := h.pos
  have q := h.rule (i+(n-1))
  rwa [show i+(n-1)+1=i+n by omega,show i+(n-1)+2=i+1+n by omega,
    h.pa i,h.pa (i+1),h.pu i,h.pu (i+1)] at q

theorem Word.above (h : Word k d n a u) (i : ℕ) : a i ≤ d+u i := by
  rw [h.unique]
  unfold excess
  omega

theorem Word.refute (h : Word (2*r) d n a u)
    (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1)) (bad : failed r t n a) :
    ¬Claim r d := by
  let F (i : ℕ) := code (a i) (u i) d
  apply Loads.failure_of_witness hr ht hd (F:=F) (n:=n)
  refine ⟨h.pos,?_,?_,?_⟩
  · intro i
    unfold F
    rw [h.pa i,h.pu i]
  · intro i
    exact legal (by rw [hd];exact Nat.mul_pos ht (by omega)) (h.live (i+1))
      (h.above i) (h.above (i+1)) (h.above (i+2)) (h.eq i).ge
      (h.previous i) (h.rule i) (h.rule (i+1))
  · exact lt_of_le_of_lt (sum_le_sum fun i _ => cost_le (a i) (u i) d (2*r)) bad

theorem of_witness (hr : 2 ≤ r) {F : ℕ → Letter d} (h : Loads.Witness r t d n F) :
    ∃ a, Word (2*r) d n a (excess d n a) ∧ failed r t n a ∧ ∀ i, a i ≤ 2*d := by
  obtain ⟨pos,per,go,cost⟩ := h
  have hk : 0 < 2*r := by omega
  let a (i : ℕ) := width (2*r) (F i)
  let u := excess d n a
  have pa : Function.Periodic a n := fun i => congrArg (width (2*r)) (per i)
  have pu : Function.Periodic u n := by
    intro i
    unfold u excess
    rw [show i+n+(n-1)=i+(n-1)+n by omega,show i+n+1=i+1+n by omega,
      pa _,pa _,pa _]
  have prev (i : ℕ) : Legal (2*r) (F (i+(n-1))) (F i) (F (i+1)) := by
    have q := go (i+(n-1))
    rwa [show i+(n-1)+1=i+n by omega,show i+(n-1)+2=i+1+n by omega,per i,per (i+1)] at q
  have bal (i : ℕ) : a (i+(n-1))+a i+a (i+1) = d+u i :=
    (Nat.add_sub_of_le (positive hk (prev i)).le).symm
  have caps (i : ℕ) (j) (hj : j < 2*r) : cell (F i) j ≤ u i :=
    below (prev i) (bal i) j hj
  have eq (i : ℕ) : a i+a (i+1)+a (i+2) = d+u (i+1) := by
    have e := bal (i+1)
    rwa [show i+1+(n-1)=i+n by omega,pa i] at e
  refine ⟨a,⟨pos,pa,pu,fun i => occupied hk (prev i),?_,eq,?_⟩,cost,?_⟩
  · intro i
    exact lt_of_lt_of_le (prev i).1 (caps i 0 hk)
  · exact fun i => pivot (go i) (eq i) (caps i) (caps (i+2))
  intro i
  unfold a width
  rw [mass_eq]
  exact (min_le_left _ _).trans (Nat.le_of_lt_succ (F i).1.isLt)

theorem width_iff (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1)) :
    ¬Claim r d ↔ ∃ n ≤ Loads.limit d t, ∃ a, Word (2*r) d n a (excess d n a) ∧
      failed r t n a ∧ ∀ i, a i ≤ 2*d := by
  constructor
  · intro no
    obtain ⟨n,b,F,ok⟩ := Loads.witness_of_failure hr ht hd no
    exact ⟨n,b,of_witness hr ok⟩
  rintro ⟨_,_,_,h,e,_⟩
  exact h.refute hr ht hd e

end E612.Odd.Scalar
