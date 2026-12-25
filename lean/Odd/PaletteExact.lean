import Odd.Exact
import Odd.PaletteDegree
import Odd.PaletteBFS

/-! Exact finite criterion with a quadratic alphabet.
There are at most ((2d+1)(d+1))² variables, one per ordered pair.
The local condition on a triple has 2r slots to test. -/
namespace E612.Odd.Palette
open Finset
variable {d k p l r t : ℕ} {F : ℕ → Letter d}

theorem word_bound (hr : 2 ≤ r) (ht : 0 < t) (cl : Claim r (t*(3*r-1)))
    {F : ℕ → Letter (t*(3*r-1))} (h : Valid (2*r) l F) :
    r*t*l ≤ units (2*r) l F + (5*(t*(3*r-1))+1) := by
  have hk : 2 ≤ 2*r := by omega
  have hd : 0 < t*(3*r-1) := Nat.mul_pos ht (by omega)
  obtain ⟨hc,span⟩ := spine (row (2*r) l F) hk (L:=l+4) (by omega) (anchor hk hd h)
  have e := exact_diameter hr ht cl _ _ hc (ccliqueFree _ _ _) (min_eq hk h)
  rw [total l F hk] at e
  exact (Nat.mul_le_mul_left _ ((show l ≤ l+4 by omega).trans span)).trans e

/-- Extend a word by one letter and charge its former final letter. -/
theorem append (h : Valid k l F) (C : Letter d) (e : Legal k (F l) (F (l+1)) C) :
    ∃ H, Valid k (l+1) H ∧ H (l+1) = F (l+1) ∧ H (l+2) = C ∧
      units k (l+1) H = units k l F + mass k (F (l+1)) := by
  let H := fun j => if j=l+2 then C else F j
  have same : ∀ j ≤ l+1, H j = F j := by
    intro j hj
    exact ite_eq_right (by omega)
  have last : H (l+2) = C := ite_eq_left rfl
  refine ⟨H,?_,same _ le_rfl,last,?_⟩
  · intro i hi
    rw [same _ (by omega),same _ (by omega)]
    by_cases z : i=l
    · subst i
      rwa [last]
    rw [same _ (by omega)]
    exact h i (by omega)
  · unfold units
    rw [sum_range_succ,same _ le_rfl]
    congr 1
    exact sum_congr rfl fun i hi => by rw [same _ (by have := mem_range.mp hi; omega)]

theorem potential (bound : ∀ {l} {F : ℕ → Letter d}, Valid k l F →
    p*l ≤ units k l F + (5*d+1)) : Pass k d p := by
  classical
  let q := fun A B : Letter d =>
    (range (5*d+2)).filter (fun v => ∃ l F, Valid k l F ∧ F l=A ∧ F (l+1)=B ∧
      units k l F + v = p*l)
  have ne : ∀ A B, (q A B).Nonempty := by
    intro A B
    exact ⟨0,mem_filter.mpr ⟨by simp,0,(fun i => if i=0 then A else B),
      by simp [Valid],by simp,by simp,by simp [units]⟩⟩
  let f := fun A B => (q A B).max' (ne A B)
  have mem : ∀ A B, f A B ∈ q A B := fun _ _ => max'_mem _ _
  refine ⟨fun A B => ⟨f A B,mem_range.mp (mem_filter.mp (mem A B)).1⟩,?_⟩
  intro A B C e
  change f A B + p ≤ mass k B + f B C
  obtain ⟨l,F,h,rfl,rfl,eq⟩ := (mem_filter.mp (mem A B)).2
  obtain ⟨H,g,s,t,u⟩ := append h C e
  by_cases high : p*(l+1) ≤ units k (l+1) H
  · rw [Nat.mul_succ] at high
    omega
  have cost := bound g
  have val : p*(l+1)-units k (l+1) H ∈ q (F (l+1)) C :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),l+1,H,g,s,t,by omega⟩
  have best : p*(l+1)-units k (l+1) H ≤ f (F (l+1)) C := le_max' _ _ val
  rw [Nat.mul_succ] at best high
  omega

theorem exact_iff (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ Pass (2*r) (t*(3*r-1)) (r*t) :=
  ⟨fun h => potential (word_bound hr ht h),sufficient hr ht⟩

theorem degree_iff (hr : 2 ≤ r) (hd : 2 ≤ d) (hm : 3*r-1 ∣ d) :
    Claim r d ↔ Pass (2*r) d (r*(d/(3*r-1))) := by
  obtain ⟨t,rfl⟩ := hm
  have ht : 0 < t := by by_contra! h; rw [show t=0 by omega,mul_zero] at hd; omega
  rw [Nat.mul_div_cancel_left t (by omega),mul_comm (3*r-1) t,exact_iff hr ht]

end E612.Odd.Palette
