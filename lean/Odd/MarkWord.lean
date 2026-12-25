import Odd.Mark
import Odd.BalancedCycle
/-! The marker for one layer must work simultaneously for both of its
neighbours. The two inequalities are checked one step apart. -/
namespace E612.Odd.Mark
open Scalar
variable {r Q d n : ℕ} {a u : ℕ → ℕ} {T : ℕ → Tag Q}

def Ready (r n : ℕ) (a u : ℕ → ℕ) (T : ℕ → Tag Q) (i : ℕ) :=
  shape r (a i) (u i) (T i) ∧
  left r (a i) (a (i+(n-1))) (u (i+(n-1))) (T i) ∧
  right r (a i) (a (i+1)) (u (i+1)) (T i)

def Run (r : ℕ) (a u : ℕ → ℕ) (T : ℕ → Tag Q) :=
  ∀ i, test r (a i) (a (i+1)) (a (i+2)) (u (i+1)) (T i) (T (i+1)) (T (i+2))

theorem mark (hr : 2 ≤ r) (h : Word (2*r) d n a u) :
    ∃ T : ℕ → Tag (limit r d), Function.Periodic T n ∧
      (∀ i, Ready r n a u T i) := by
  have p := h.pos
  have e (i : ℕ) := h.contacts (i+(n-1))
  simp only [show ∀ i, i+(n-1)+1=i+n by intro;omega,
    show ∀ i, i+(n-1)+2=i+1+n by intro;omega,h.pa _,h.pu _] at e
  choose t ht using fun i => allocate hr (h.above i) (h.live i) (h.full i) (e i)
  refine ⟨fun j => t (j%n),fun i => by simp,?_⟩
  intro i
  have f := ht (i%n)
  have qa (j : ℕ) : a (i%n+j) = a (i+j) := by
    rw [← periodic_mod h.pa (i%n+j),Nat.mod_add_mod,periodic_mod h.pa]
  have qv (j : ℕ) : u (i%n+j) = u (i+j) := by
    rw [← periodic_mod h.pu (i%n+j),Nat.mod_add_mod,periodic_mod h.pu]
  rw [periodic_mod h.pa,periodic_mod h.pu,qa,qa,qv,qv] at f
  exact f

theorem complete (hr : 2 ≤ r) (h : Word (2*r) d n a u) (e : ∀ i, Ready r n a u T i) :
    Run r a u T := by
  intro i
  have p := h.pos
  have l := (e (i+2)).2.1
  rw [show i+2+(n-1)=i+1+n by omega,h.pa _,h.pu _] at l
  refine ⟨(e (i+1)).1,(e i).2.2,l,?_⟩
  intro eq
  have z := (e (i+1)).1
  rw [eq] at z
  have low := (le_half (h.full (i+1)) (show a (i+1) ≤ r*u (i+1) from z)).resolve_right (by omega)
  rw [draw_eq (e i).1 low,draw_eq (e (i+2)).1 low]
  exact (h.contacts i).2

theorem to_word (hr : 2 ≤ r) (pos : 0 < n)
    (pa : Function.Periodic a n) (pu : Function.Periodic u n) (pt : Function.Periodic T n)
    (live : ∀ i, 0 < a i) (full : ∀ i, 0 < u i)
    (eq : ∀ i, a i+a (i+1)+a (i+2) = d+u (i+1)) (run : Run r a u T) :
    Word (2*r) d n a u := by
  refine ⟨pos,pa,pu,live,full,eq,?_⟩
  intro i
  have pre := run (i+(n-1))
  rw [show i+(n-1)+1=i+n by omega,show i+(n-1)+2=i+1+n by omega,pa _,pa _,pt _,pt _,pu _] at pre
  exact contact_pivot (sound (by omega) (full _) (run i) pre.1 (run (i+1)).1
    pre.2.2.1 (run (i+1)).2.1)
end E612.Odd.Mark
