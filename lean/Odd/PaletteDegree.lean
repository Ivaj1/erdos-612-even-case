import Odd.PaletteBuild

/-! The prescribed degree is attained at the initial vertex. -/
namespace E612.Odd.Palette
open Finset
variable {d k i j l c : ℕ} {F : ℕ → Letter d}

theorem contact (F : ℕ → Letter d) (hk : 2 ≤ k) (hc : c < k)
    (e : j = 2 ∨ j = l+3) (close : i ≤ j+1 ∧ j ≤ i+1) :
    d ≤ ∑ s ∈ range (l+4), cnb k (row k l F) i c s := by
  have eq : pad k l F j = hub k d := by rcases e with rfl|rfl <;> simp [pad]
  have h := cnb_near k (row k l F) i c j hc close
  rw [normal,row,eq,sum_hub d hk] at h
  have ab : hub k d (orient k j c) ≤ d := by
    unfold hub spike
    split_ifs <;> omega
  have low : d ≤ cnb k (row k l F) i c j := by omega
  exact low.trans (single_le_sum (f:=cnb k (row k l F) i c)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))

theorem pendant (l : ℕ) (F : ℕ → Letter d) (hk : 2 ≤ k) :
    (∑ s ∈ range (l+4), cnb k (row k l F) 0 0 s) = d := by
  have h₀ := cnb_near k (row k l F) 0 0 0 (by omega) (by omega)
  have h₁ := cnb_near k (row k l F) 0 0 1 (by omega) (by omega)
  rw [normal,row,show pad k l F 0 = spike 1 0 by simp [pad],sum_spike _ (by omega)] at h₀
  rw [normal,row,show pad k l F 1 = spike d 0 by simp [pad],sum_spike _ (by omega)] at h₁
  simp [spike,orient,show k-1 ≠ 0 by omega] at h₀ h₁
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega)) _]
  · exact h₁
  intro j _ hj
  by_cases e : j = 0
  · subst j; exact h₀
  · exact cnb_far _ _ _ _ _ (by omega)

theorem middle (hc : c < k) (h : Valid k l F) (hi : i+2 < l)
    (occ : 0 < row k l F (i+4) c) :
    d ≤ ∑ s ∈ range (l+4), cnb k (row k l F) (i+4) c s := by
  have h₁ := near (i:=i+4) (j:=i+3) l F hc (by omega)
  have h₂ := near (i:=i+4) (j:=i+4) l F hc (by omega)
  have h₃ := near (i:=i+4) (j:=i+5) l F hc (by omega)
  rw [mid (i:=i) F k (by omega)] at h₁
  rw [mid (i:=i+1) F k (by omega)] at h₂
  rw [mid (i:=i+2) F k (by omega)] at h₃
  rw [row,mid (i:=i+1) F k (by omega)] at occ
  have hue : k-1-orient k (i+4) c = orient k (i+3) c := by
    have a := opposite hc (i+3)
    have b := inside hc (i+3)
    change orient k (i+4) c = _ at a
    omega
  have usable := (h (i+1) (by omega)).2 _ (inside hc (i+4)) occ
  rw [hue] at usable
  rw [opposite hc (i+4),hue] at h₃
  have sub : ({i+3,i+4,i+5} : Finset ℕ) ⊆ range (l+4) := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rw [mem_range]; omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Nat.zero_le _))
  rw [sum_insert (by simp),sum_pair (by omega),h₁,h₂,h₃,← add_assoc]
  exact usable

theorem min_eq (hk : 2 ≤ k) (h : Valid k l F) :
    (CG (l+4) k (row k l F)).minDegree = d := by
  let root : Wx (l+4) k (row k l F) :=
    ⟨⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by change 0 < row k l F 0 0; simp [row,pad,orient,spike]⟩⟩
  have : Nonempty (Wx (l+4) k (row k l F)) := ⟨root⟩
  refine le_antisymm ((SimpleGraph.minDegree_le_degree _ root).trans ?_)
    (SimpleGraph.le_minDegree_of_forall_le_degree _ _ ?_)
  · rw [cdegree]
    exact (pendant l F hk).le
  rintro ⟨⟨i,hi⟩,⟨c,hc⟩,⟨x,hx⟩⟩
  rw [cdegree]
  change d ≤ ∑ s ∈ range (l+4), cnb k (row k l F) i c s
  have occ : 0 < row k l F i c := Nat.zero_lt_of_lt hx
  by_cases first : i=0
  · subst i
    have e : c=0 := by
      by_contra bad
      simp [row,pad,orient,spike,bad] at occ
    subst c
    exact (pendant _ _ hk).ge
  by_cases left : i ≤ 3
  · exact contact F hk hc (Or.inl rfl) (by omega)
  by_cases right : l+2 ≤ i
  · exact contact F hk hc (Or.inr rfl) (by omega)
  obtain ⟨j,rfl⟩ : ∃ j, i=j+4 := ⟨i-4,by omega⟩
  exact middle hc h (by omega) occ

end E612.Odd.Palette
