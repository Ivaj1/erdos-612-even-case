import Odd.LoopMirror

/-! The state space need not be finite. Only profitable sources have
to fit in a finite set. Shortening adapts Circuit.bounded to this case. -/
namespace E612.Odd.Mirror
open Finset
variable {α : Type} {E : α → α → Prop} {cost : α → ℕ} {p l : ℕ} {F : Finset α}

def clear (E : α → α → Prop) (cost : α → ℕ) (p : ℕ) :=
  ¬∃ n y, Circuit.loop E cost p n y

theorem budget (none : clear E cost p)
    (finite : ∀ v w, E v w → cost v < p → v ∈ F)
    {x : ℕ → α} (valid : ∀ i < l, E (x i) (x (i+1))) :
    p*l ≤ (∑ i ∈ range l, cost (x i)) + p*F.card := by
  classical
  induction l using Nat.strong_induction_on generalizing x with
  | ind l ih =>
    by_cases rep : ∃ a b, a < b ∧ b ≤ l ∧ x a = x b
    case neg =>
      let I := (range l).filter fun i => cost (x i) < p
      have sub : I.card ≤ F.card := by
        apply card_le_card_of_injOn x
        · intro i hi
          obtain ⟨ht,q⟩ := mem_filter.mp hi
          exact finite _ _ (valid i (mem_range.mp ht)) q
        intro i hi j hj h
        have a := mem_range.mp (mem_filter.mp hi).1
        have b := mem_range.mp (mem_filter.mp hj).1
        rcases lt_trichotomy i j with e|e|e
        · exact False.elim (rep ⟨i,j,e,b.le,h⟩)
        · exact e
        exact False.elim (rep ⟨j,i,e,a.le,h.symm⟩)
      have h : (∑ _i ∈ range l, p) ≤
          ∑ i ∈ range l, (cost (x i) + if cost (x i) < p then p else 0) := by
        apply sum_le_sum
        intro i _
        split <;> omega
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,
          mul_comm l,mul_comm _ p] at h
      exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ sub) _)
    obtain ⟨a,b,lt,lim,eq⟩ := rep
    have seg : p*(b-a) ≤ ∑ i ∈ range (b-a), cost (x (a+i)) := by
      by_contra! gain
      apply none
      refine ⟨b-a,Circuit.close (x:=fun i => x (a+i)) (by omega) ?_ ?_ gain⟩
      · simpa [Nat.add_sub_of_le lt.le] using eq
      intro i h
      exact valid (a+i) (by omega)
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

def scores (E : α → α → Prop) (cost : α → ℕ) (p : ℕ) (v : α) : Set ℝ :=
  {s | ∃ (x : ℕ → α) (l : ℕ), x l=v ∧ (∀ i < l, E (x i) (x (i+1))) ∧
    s = ((p*l:ℕ):ℝ) - ((∑ i ∈ range l, cost (x i):ℕ):ℝ)}

theorem duality (none : clear E cost p) (finite : ∀ v w, E v w → cost v < p → v ∈ F) :
    ∃ H : α → ℝ, (∀ v, 0 ≤ H v ∧ H v ≤ ((p*F.card:ℕ):ℝ)) ∧
      ∀ v w, E v w → H v+p ≤ H w+cost v := by
  let S := scores E cost p
  have init (v : α) : (0:ℝ) ∈ S v :=
    ⟨fun _ => v,0,rfl,by simp,by simp⟩
  have bd (v : α) : ∀ s ∈ S v, s ≤ ((p*F.card:ℕ):ℝ) := by
    rintro _ ⟨x,l,rfl,h,rfl⟩
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast budget none finite h
  have bound (v : α) : BddAbove (S v) := ⟨_,fun _ => bd v _⟩
  refine ⟨fun v => sSup (S v),fun v =>
    ⟨le_csSup (bound v) (init v),csSup_le ⟨_,init v⟩ (bd v)⟩,?_⟩
  intro v w ok
  rw [← le_sub_iff_add_le]
  apply csSup_le ⟨_,init v⟩
  rintro _ ⟨x,l,rfl,h,rfl⟩
  let y (i : ℕ) := if i ≤ l then x i else w
  have same (i : ℕ) (hi : i ≤ l) : y i = x i := ite_eq_left hi
  have endpt : y (l+1) = w := ite_eq_right (by omega)
  have h' (i) (hi : i < l+1) : E (y i) (y (i+1)) := by
    rw [same _ (by omega)]
    rcases (show i ≤ l by omega).eq_or_lt with e|e
    · rw [e,endpt];exact ok
    rw [same _ (by omega)]
    exact h i e
  have z : ((p*(l+1):ℕ):ℝ)-((∑ i ∈ range (l+1), cost (y i):ℕ):ℝ) ≤ sSup (S w) :=
    le_csSup (bound w) ⟨y,l+1,endpt,h',rfl⟩
  have q : (∑ i ∈ range l, cost (y i)) = ∑ i ∈ range l, cost (x i) :=
    sum_congr rfl fun i hi => by rw [same i (mem_range.mp hi).le]
  rw [sum_range_succ,q,same _ le_rfl] at z
  push_cast at z ⊢
  linarith

end E612.Odd.Mirror
