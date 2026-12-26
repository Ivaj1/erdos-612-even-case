import Odd.PortGraph

/-! Exact finite decision and a complete antisymmetric dual. -/
namespace E612.Odd.Port
open Finset Scalar Circuit
variable {r t d : ℕ}

def states (d t : ℕ) := (2*d+1)^2*(3*slots t+1)

theorem vertices (d t : ℕ) : Fintype.card (Node d t) = states d t := by
  simp only [Node,Code,Fintype.card_prod,Fintype.card_fin]
  unfold states;ring

theorem cycle_iff (b : Band r t d) :
    ¬Claim r d ↔ ∃ n, ∃ x : ℕ → Node d t, loop (edge r) ahead (r*t) n x := by
  constructor
  · intro no
    obtain ⟨n,_,a,h,fail,bd⟩ := (width_iff b.rank b.pos b.degree).mp no
    exact ⟨n,lift b h fail bd⟩
  rintro ⟨_,_,l⟩
  obtain ⟨a,h,fail,_⟩ := recover l
  exact h.refute b.rank b.pos b.degree fail

theorem bounded_iff (b : Band r t d) :
    ¬Claim r d ↔ ∃ n ≤ states d t, ∃ x : ℕ → Node d t,
        loop (edge r) ahead (r*t) n x := by
  rw [cycle_iff b,← vertices]
  exact ⟨fun ⟨_,_,l⟩ => Mark.short l,fun ⟨n,_,w⟩ => ⟨n,w⟩⟩

def evaluate (r t d : ℕ) : Bool :=
  Relax.evaluate (A:=Node d t) (edge r) ahead (r*t) (r*t*Fintype.card (Node d t))

theorem evaluate_iff (b : Band r t d) : evaluate r t d = true ↔ Claim r d := by
  unfold evaluate
  rw [detect,← not_iff_not,not_not, bounded_iff b,← vertices]

theorem same (b : Band r t d) : evaluate r t d = Mark.evaluate r t := by
  apply Bool.eq_iff_iff.mpr
  rw [evaluate_iff b,Mark.evaluate_iff b.rank b.pos,← b.degree]

theorem word_iff (b : Band r t d) :
    ¬Claim r d ↔ ∃ n ≤ states d t, ∃ a, Word (2*r) d n a (excess d n a) ∧
      failed r t n a ∧ ∀ i, a i ≤ 2*d := by
  constructor
  · intro no
    obtain ⟨n,le,x,l⟩ := (bounded_iff b).mp no
    exact ⟨n,le,recover l⟩
  rintro ⟨n,_,a,h,f,_⟩
  exact h.refute b.rank b.pos b.degree f

def Prices (r : ℕ) (A : Node d t → ℤ) :=
  (∀ v, A (back v) = - A v) ∧
    ∀ v w, edge r v w → A (back v) + A w + 2*(ahead v : ℤ) ≥ 2*(↑(r*t) : ℤ)

theorem dual (b : Band r t d) : Claim r d ↔ ∃ A : Node d t → ℤ, Prices r A := by
  constructor
  · intro yes
    have e := (evaluate_iff b).mpr yes
    unfold evaluate at e
    obtain ⟨f,h⟩ := (Relax.evaluate_iff _ _ _ _).mp e
    refine ⟨fun v => (f v).val - ((f (back v)).val : ℤ),?_,?_⟩
    · intro v;simp only [twice];omega
    intro v w vw
    have q := h _ _ vw
    have p := h _ _ (reverse vw)
    have eq : ahead (back w) = ahead v := vw.1.symm
    simp only [twice]
    omega
  rintro ⟨A,rev,h⟩
  by_contra no
  obtain ⟨n,x,_,per,go,bad⟩ := (cycle_iff b).mp no
  have rep : Function.Periodic (fun i => A (x i)) n := fun i => by simp only [per i]
  have ph : ∑ i ∈ range n, A (x (i+1)) = ∑ i ∈ range n, A (x i) := shift rep
  have all (i : ℕ) : 2*(↑(r*t) : ℤ)+A (x i) ≤ A (x (i+1))+2*(ahead (x i) : ℤ) := by
    have hh := h _ _ (go i)
    rw [rev] at hh
    omega
  have eq := sum_le_sum (s:=range n) (fun i _ => all i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,ph,← mul_sum,
    ← Nat.cast_sum, mul_left_comm, mul_comm (n : ℤ),← Nat.cast_mul] at eq
  omega

end E612.Odd.Port
