import Odd.PaletteTest

/-! A walk with unbounded gain contains a profitable closed subwalk of
length at most the number of vertices, after deleting unprofitable loops. -/
namespace E612.Odd.Circuit
open Finset
variable {α : Type} [Fintype α] {p l n : ℕ} {E : α → α → Prop} {cost : α → ℕ}

def loop (E : α → α → Prop) (cost : α → ℕ) (p n : ℕ) (x : ℕ → α) :=
  0 < n ∧ Function.Periodic x n ∧ (∀ i, E (x i) (x (i+1))) ∧
    (∑ i ∈ range n, cost (x i)) < p*n

theorem shift {M : Type} [AddCommMonoid M] [IsCancelAdd M] {f : ℕ → M}
    (hf : Function.Periodic f n) :
    ∑ i ∈ range n, f (i+1) = ∑ i ∈ range n, f i := by
  have e : f n = f 0 := by simpa using hf 0
  exact add_right_cancel ((sum_range_succ' f n).symm.trans (by rw [sum_range_succ,e]))

theorem duplicate (x : ℕ → α) :
    ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card α ∧ x a = x b := by
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => x i) (by simp)
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨i,j,h,Nat.le_of_lt_succ j.isLt,same⟩
  · exact ⟨j,i,h,Nat.le_of_lt_succ i.isLt,same.symm⟩

omit [Fintype α] in
theorem close {x : ℕ → α} (pos : 0 < n) (endpt : x 0 = x n)
    (valid : ∀ i < n, E (x i) (x (i+1)))
    (gain : ∑ i ∈ range n, cost (x i) < p*n) :
    ∃ y, loop E cost p n y := by
  refine ⟨fun i => x (i%n),pos,fun i => by simp,?_,?_⟩
  · intro i
    have hi := Nat.mod_lt i pos
    have e := valid (i%n) hi
    dsimp only
    rw [← Nat.mod_add_mod]
    rcases (show i%n+1 ≤ n by omega).eq_or_lt with h|h
    · rw [h,Nat.mod_self,endpt]
      rwa [h] at e
    rwa [Nat.mod_eq_of_lt h]
  · exact (sum_congr rfl (fun i hi => by simp [Nat.mod_eq_of_lt (mem_range.mp hi)])).trans_lt gain

theorem segment {x : ℕ → α} (none : ¬∃ n ≤ Fintype.card α, ∃ y, loop E cost p n y)
    (valid : ∀ i < l, E (x i) (x (i+1))) {a b : ℕ} (lt : a < b)
    (lim : b ≤ Fintype.card α) (hi : b ≤ l) (eq : x a = x b) :
    p*(b-a) ≤ ∑ i ∈ range (b-a), cost (x (a+i)) := by
  by_contra! gain
  apply none
  refine ⟨b-a,by omega,close (x:=fun i => x (a+i)) (by omega) ?_ ?_ gain⟩
  · simpa [Nat.add_sub_of_le lt.le] using eq
  intro i h
  exact valid (a+i) (by omega)

theorem bounded (none : ¬∃ n ≤ Fintype.card α, ∃ y, loop E cost p n y)
    {x : ℕ → α} (valid : ∀ i < l, E (x i) (x (i+1))) :
    p*l ≤ (∑ i ∈ range l, cost (x i)) + p*Fintype.card α := by
  induction l using Nat.strong_induction_on generalizing x with
  | ind l ih =>
    by_cases hsmall : l ≤ Fintype.card α
    · exact (Nat.mul_le_mul_left _ hsmall).trans (Nat.le_add_left _ _)
    obtain ⟨a,b,lt,lim,eq⟩ := duplicate x
    have seg := segment none valid lt lim (by omega) eq
    let y (i : ℕ) := if i < a then x i else x (b+(i-a))
    have start (i : ℕ) (h : i ≤ a) : y i = x i := by
      rcases h.eq_or_lt with h|h
      · simp [y,h,eq]
      exact ite_eq_left h
    have tail (i : ℕ) : y (a+i) = x (b+i) := by simp [y]
    have rest := ih (a+(l-b)) (by omega) (x:=y) (by
      intro i hi
      by_cases v : i < a
      · rw [start i v.le,start (i+1) (by omega)]
        exact valid i (by omega)
      rw [show i=a+(i-a) by omega,tail,add_assoc,tail]
      exact valid (b+(i-a)) (by omega))
    rw [sum_range_add,show ∑ i ∈ range a, cost (y i) = ∑ i ∈ range a, cost (x i) from
      sum_congr rfl (fun i hi => by rw [start i (mem_range.mp hi).le])] at rest
    simp only [tail] at rest
    have sp : ∑ i ∈ range l, cost (x i) = (∑ i ∈ range b, cost (x i)) +
        ∑ i ∈ range (l-b), cost (x (b+i)) := by
      simpa only [Nat.add_sub_of_le (show b ≤ l by omega)] using
        sum_range_add (fun i => cost (x i)) b (l-b)
    have sq : ∑ i ∈ range b, cost (x i) = (∑ i ∈ range a, cost (x i)) +
        ∑ i ∈ range (b-a), cost (x (a+i)) := by
      simpa only [Nat.add_sub_of_le lt.le] using sum_range_add (fun i => cost (x i)) a (b-a)
    rw [sp,sq,show p*l=p*(a+(l-b))+p*(b-a) by rw [← Nat.mul_add]; congr 1; omega]
    omega

end E612.Odd.Circuit
