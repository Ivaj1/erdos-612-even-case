import Odd.StripLocal
import Odd.CrossCycle

/-! A nonselected edge still has nonnegative charge. Selected edges
remain at distance at least three, also at the new corner. -/
namespace E612.Odd.Cross.Strip
open Scalar Finset
set_option maxHeartbeats 3200000
variable {r d n : ℕ} {a u : ℕ → ℕ} {F : ℕ → ℕ → ℚ}

abbrev mark (r d : ℕ) (a : ℕ → ℕ) (i : ℕ) := lit r d (a i) (a (i+1))

def start (r d : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℚ :=
  if mark r d a i then half r d (a (i+1)) (u (i+1)) (a i) else 0
def stop (r d : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℚ :=
  if mark r d a (i+3) then half r d (a (i+3)) (u (i+3)) (a (i+4)) else 0
def near (r d : ℕ) (a u : ℕ → ℕ) (i : ℕ) :=
  share (mark r d a i) (mark r d a (i+3)) (edge r d a u (i+1))
def far (r d : ℕ) (a u : ℕ → ℕ) (i : ℕ) :=
  share (mark r d a (i+3)) (mark r d a i) (edge r d a u (i+2))

variable (h : Word (2*r) d n a u)
include h
theorem spaced (i) (s : mark r d a i) : ¬mark r d a (i+1) ∧ ¬mark r d a (i+2) := by
  have b := h.eq i
  have t := h.eq (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at t
  simp only [mark,lit,Nat.add_assoc,Nat.reduceAdd] at s ⊢
  omega

theorem once (hr : 193 ≤ r) (hd : d=9*(3*r-1)) (i : ℕ) :
    start r d a u (i+3) + near r d a u (i+2) + far r d a u (i+1) + stop r d a u i ≤
      edge r d a u (i+3) := by
  have pos : ¬mark r d a (i+3) → 0 ≤ edge r d a u (i+3) := by
    intro no
    rw [edge_eq]
    apply h.safe
    unfold mark lit at no
    unfold small
    omega
  have s₁ := spaced h (i+1)
  have s₂ := spaced h (i+2)
  have s₃ := spaced h (i+3)
  have s₄ := spaced h (i+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at s₁ s₂ s₃ s₄
  simp only [start,near,far,stop,Nat.add_assoc,Nat.reduceAdd,share]
  by_cases e : mark r d a (i+3)
  · have b : ¬mark r d a (i+1) := fun z => (s₁ z).2 e
    have c : ¬mark r d a (i+2) := fun z => (s₂ z).1 e
    simp only [ite_eq_left e,ite_eq_right b,ite_eq_right c,ite_eq_right (s₃ e).1,ite_eq_right (s₃ e).2,
      edge,bond,Nat.add_assoc,Nat.reduceAdd]
    exact le_of_eq (by ring)
  have ge := pos e
  simp only [ite_eq_right e,zero_add,add_zero]
  by_cases b : mark r d a (i+2)
  · have c : ¬mark r d a (i+1) := fun z => (s₁ z).1 b
    simp [b,c,(s₂ b).2]
  by_cases c : mark r d a (i+4)
  · simp [c,b,(s₄ c).1]
  simp only [ite_eq_right b,ite_eq_right c]
  split_ifs <;> linarith only [ge]

theorem cycle (v : Valid r d F) : 0 ≤ ∑ i ∈ range n, charge r d a u i := by
  let V := fun i => F (a (i+1)) (a i)
  have pv : Function.Periodic V n := by
    intro i;unfold V;rw [show i+n+1=i+1+n by omega,h.pa _,h.pa _]
  have ps : Function.Periodic (start r d a u) n := by
    intro i;simp only [start,mark,lit,show i+n+1=i+1+n by omega,h.pa _,h.pu _]
  have pe : Function.Periodic (edge r d a u) n := by
    intro i;unfold edge;rw [show i+n+1=i+1+n by omega,h.pa _,h.pa _,h.pu _,h.pu _]
  have pl : Function.Periodic (mark r d a) n := by
    intro i;unfold mark;rw [show i+n+1=i+1+n by omega,h.pa _,h.pa _]
  have pn : Function.Periodic (near r d a u) n := by
    intro i;unfold near
    simp only [show i+n+3=i+3+n by omega,show i+n+1=i+1+n by omega,pl _,pe _]
  have pf : Function.Periodic (far r d a u) n := by
    intro i;unfold far
    simp only [show i+n+3=i+3+n by omega,show i+n+2=i+2+n by omega,pl _,pe _]
  have step (i : ℕ) : V (i+3)-V i ≤
      start r d a u i + near r d a u i + far r d a u i + stop r d a u i :=
    transfer v ⟨h.live _,h.live _,h.live _,h.live _⟩ (window h i)
  have lower := sum_le_sum (s:=range n) (fun i _ => step i)
  have upper := sum_le_sum (s:=range n) (fun i _ => once h v.rank v.deg i)
  rw [sum_sub_distrib,shift _ pv,sub_self,sum_add_distrib,sum_add_distrib,sum_add_distrib] at lower
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,shift _ ps,shift _ pn,shift _ pf,shift _ pe] at upper
  simpa only [edge_eq] using lower.trans upper

omit h in
theorem claim (v : Valid r d F) : Claim r d := by
  have hr : 2 ≤ r := by have := v.rank;omega
  have ht : 0 < (9:ℕ) := by decide
  by_contra no
  obtain ⟨n,_,a,w,bad,_⟩ := (width_iff hr ht v.deg).mp no
  have step := cycle w v
  rw [w.account hr v.deg] at step
  have hn : (∑ i ∈ range n, (a i:ℚ)) < r*9*(n:ℚ) := by unfold failed at bad;exact_mod_cast bad
  have pos : (2:ℚ) ≤ r := by exact_mod_cast hr
  exact step.not_gt (mul_neg_of_pos_of_neg
    (by have : (0:ℚ) < 3*r-1 := by linarith
        positivity) (sub_neg.mpr hn))
end E612.Odd.Cross.Strip
