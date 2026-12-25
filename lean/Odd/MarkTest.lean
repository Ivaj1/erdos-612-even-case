import Odd.MarkGraph
import Odd.LoopTest

/-! For fixed t the number of states is quadratic in d.
All equivalences below use the original exact minimum degree. -/
namespace E612.Odd.Mark
open Finset Circuit Scalar
variable {r t d Q : ℕ}

theorem stamps (Q : ℕ) : 2*Fintype.card (Stamp Q) = Q*(Q+1) := by
  simp only [Stamp,Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1) Q,sum_add_distrib,sum_const,card_range,
    smul_eq_mul,mul_one,mul_comm,add_mul,sum_range_id_mul_two]
  cases Q <;> simp; ring

def states (d Q : ℕ) := (2*d+1)^2*(Q*(Q+1)+1)

theorem vertices (d Q : ℕ) : Fintype.card (Node d Q) = states d Q := by
  simp only [Node,Badge,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,
    Fintype.card_bool,stamps]
  unfold states
  ring

theorem size_bound (hr : 2 ≤ r) (hd : d=t*(3*r-1)) :
    limit r d ≤ 5*t := by
  have up := Nat.mul_le_mul_left t (show 3*r-1 ≤ 5*(r-1) by omega)
  have lb := Nat.div_mul_le_self (d-1) (r-1)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r-1 by omega)
  unfold limit
  exact lb.trans ((Nat.sub_le _ _).trans (by rw [hd]; linarith only [up]))

theorem quadratic (hr : 2 ≤ r) (hd : d=t*(3*r-1)) :
    Fintype.card (Node d (limit r d)) ≤ (2*d+1)^2*((5*t)*(5*t+1)+1) := by
  rw [vertices]
  have h := size_bound hr hd
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1)) 1)

def evaluate (r t : ℕ) : Bool :=
  let d := t*(3*r-1)
  let A := Node d (limit r d)
  Relax.evaluate (A:=A) (edge r) cost (r*t) (r*t*Fintype.card A)

theorem cycle_iff (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1)) :
    ¬Claim r d ↔ ∃ n, ∃ x : ℕ → Node d (limit r d), loop (edge r) cost (r*t) n x := by
  constructor
  · intro no
    obtain ⟨n,_,a,h,fail,bd⟩ := (width_iff hr ht hd).mp no
    exact ⟨n,lift hr h fail bd⟩
  rintro ⟨_,_,l⟩
  obtain ⟨a,h,fail,_⟩ := recover hr l
  exact h.refute hr ht hd fail

theorem short {A : Type} [Fintype A] {E : A → A → Prop} {c : A → ℕ} {p n : ℕ} {y : ℕ → A}
    (l : loop E c p n y) : ∃ m ≤ Fintype.card A, ∃ z, loop E c p m z := by
  classical
  by_contra no
  obtain ⟨f,hf⟩ := (Relax.evaluate_iff _ _ _ _).mp ((detect E c p).mpr no)
  obtain ⟨_,per,go,bad⟩ := l
  have eq := sum_le_sum (s:=range n) (fun i _ => hf _ _ (go i))
  have rep : Function.Periodic (fun i => (f (y i)).val) n := fun i => by simp only [per i]
  have ph : ∑ i ∈ range n, (f (y (i+1))).val = ∑ i ∈ range n, (f (y i)).val := shift rep
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,ph,mul_comm n] at eq
  omega

theorem bounded_iff (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1)) :
    ¬Claim r d ↔ ∃ n ≤ states d (limit r d), ∃ x : ℕ → Node d (limit r d),
        loop (edge r) cost (r*t) n x := by
  rw [cycle_iff hr ht hd,← vertices]
  exact ⟨fun ⟨_,_,l⟩ => short l,fun ⟨n,_,w⟩ => ⟨n,w⟩⟩

theorem evaluate_iff (hr : 2 ≤ r) (ht : 0 < t) :
    evaluate r t = true ↔ Claim r (t*(3*r-1)) := by
  unfold evaluate
  rw [detect,← not_iff_not,not_not, bounded_iff hr ht rfl,← vertices]

theorem same (hr : 2 ≤ r) (ht : 0 < t) :
    evaluate r t = Palette.evaluate r t := by
  apply Bool.eq_iff_iff.mpr
  rw [evaluate_iff hr ht,Palette.evaluate_iff hr ht]

theorem word_iff (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1)) :
    ¬Claim r d ↔ ∃ n ≤ states d (limit r d), ∃ a, Word (2*r) d n a (excess d n a) ∧
      failed r t n a ∧ ∀ i, a i ≤ 2*d := by
  constructor
  · intro no
    obtain ⟨n,le,x,l⟩ := (bounded_iff hr ht hd).mp no
    exact ⟨n,le,recover hr l⟩
  rintro ⟨n,_,a,h,f,_⟩
  exact h.refute hr ht hd f

end E612.Odd.Mark
