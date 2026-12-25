import Odd.ShortCircuit

/-! Evaluate the existence of a strict cyclic deficit without needing a
model-specific bound on potentials. -/
namespace E612.Odd.Circuit
open Finset
variable {A : Type} [Fintype A] (E : A → A → Prop) [DecidableRel E] (c : A → ℕ) (p : ℕ)

theorem attain (i : ℕ) (y : A) :
    ∃ l, ∃ x : ℕ → A, x l=y ∧ (∀ j < l, E (x j) (x (j+1))) ∧
      (∑ j ∈ range l, c (x j)) + Relax.iter E c p i y = p*l := by
  classical
  induction i generalizing y with
  | zero => exact ⟨0,fun _ => y,rfl,by simp,by simp [Relax.iter]⟩
  | succ i ih =>
    by_cases h : Relax.iter E c p (i+1) y = Relax.iter E c p i y
    · rw [h];exact ih y
    have ne : (univ : Finset A).Nonempty := ⟨y,mem_univ _⟩
    obtain ⟨z,_,v⟩ := exists_mem_eq_sup univ ne
      (fun x => if E x y then Relax.iter E c p i x + p - c x else 0)
    have f := Relax.upward E c p i y
    have eq : Relax.iter E c p (i+1) y = max (Relax.iter E c p i y)
        (if E z y then Relax.iter E c p i z+p-c z else 0) := by rw [Relax.iter,Relax.raise,v]
    split at eq
    next ez =>
      obtain ⟨l,x,last,ok,bal⟩ := ih z
      let x' (j : ℕ) := if j=l+1 then y else x j
      have same (j : ℕ) (hj : j ≤ l) : x' j = x j := ite_eq_right (by omega)
      refine ⟨l+1,x',ite_eq_left rfl,?_,?_⟩
      · intro j hj
        rw [same _ (by omega)]
        rcases (show j ≤ l by omega).eq_or_lt with hj|hj
        · rw [hj,last,show x' (l+1)=y from ite_eq_left rfl];exact ez
        rw [same _ hj];exact ok _ hj
      · have all : (∑ j ∈ range l, c (x' j)) = ∑ j ∈ range l, c (x j) :=
          sum_congr rfl (fun j hj => by rw [same j (mem_range.mp hj).le])
        rw [sum_range_succ,all,same _ le_rfl,last,Nat.mul_succ]
        omega
    omega

variable [DecidableEq A]
theorem detect :
    Relax.evaluate E c p (p*Fintype.card A) = true ↔
      ¬∃ n ≤ Fintype.card A, ∃ y, loop E c p n y := by
  rw [Relax.evaluate_iff]
  constructor
  · rintro ⟨f,hf⟩ ⟨n,_,y,_,per,go,bad⟩
    have eq := sum_le_sum (s:=range n) (fun i _ => hf _ _ (go i))
    have rep : Function.Periodic (fun i => (f (y i)).val) n := fun i => by simp only [per i]
    have ph : ∑ i ∈ range n, (f (y (i+1))).val = ∑ i ∈ range n, (f (y i)).val := shift rep
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,ph,mul_comm n] at eq
    omega
  intro no
  rw [← Relax.correct,Relax.accepts,decide_eq_true_eq]
  intro y
  obtain ⟨l,x,_,ok,h⟩ := attain E c p (Relax.steps A (p*Fintype.card A)) y
  have z := bounded no ok
  omega
end E612.Odd.Circuit
