import Odd.Stroke

/-! An open route with room for two cliques at its first layer.
This allows a period to close with a singleton layer. -/
namespace E612.Odd.Stroke
open Finset
variable {k d l m n z : ℕ} {x y : ℕ} {a b c e : Tile}

inductive Start (k d : ℕ) : Tile → ℕ → Tile → ℕ → ℕ → ℕ → Prop
  | cons {c a e : Tile} {x y l n : ℕ} : At k d c a x → 2+a.groups ≤ k →
    Line k d a x e y l n → Start k d c a.size e y (l+1) (a.size+n)

theorem Start.line (h : Start k d c x e y l n) : Line k d c x e y l n := by
  cases h with
  | cons h _ v => exact .cons h v

theorem Start.get (h : Start k d c x e y l n) :
    ∃ F : ℕ → Tile, F 0 = c ∧ (F 1).size = x ∧ F l = e ∧ (F (l+1)).size = y ∧
      (∀ i < l, At k d (F i) (F (i+1)) (F (i+2)).size) ∧
      (∑ i ∈ range l, (F (i+1)).size) = n ∧ 2+(F 1).groups ≤ k := by
  induction h with
  | @cons a e x y l n H H' h =>
    obtain ⟨F,h₀,h₁,h₂,h₃,loc,total⟩ := h.get
    refine ⟨fun i => Nat.casesOn (motive := fun _ => Tile) i c F,rfl,by simpa using congrArg Tile.size h₀,
      h₂,h₃,?_,?_,?_⟩
    · rintro (_|i) hi
      · change At k d c (F 0) (F 1).size
        rwa [h₀,h₁]
      · exact loc i (by omega)
    · rw [sum_range_succ']
      change (∑ i ∈ range l, (F (i+1)).size) + (F 0).size = _
      rw [total,h₀,Nat.add_comm]
    · change 2+(F 0).groups ≤ k
      rwa [h₀]

theorem endpoint {r t s : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (hd : d = t*(3*r-1))
    (h : Start (2*r) d (seam s) x c s l n) (hl : 2 ≤ l)
    (hs : 1 ≤ s) (hs' : s+2 ≤ 2*r) (hx : 2*x ≤ d)
    (hw : At (2*r) d c (seam s) x) (loss : n+s < r*t*(l+1)) :
    ¬Claim r (t*(3*r-1)) := by
  obtain ⟨F,h₀,h₁,h₂,h₃,loc,total,hg₀⟩ := h.get
  let A := fun i => (F (i+1)).size
  let G := fun i => (F (i+1)).groups
  let Q := fun i => (F (i+1)).cap
  have hs₀ : ∀ i < l, 0 < Q i ∧ Q i ≤ A i := by
    intro i hi
    exact ⟨(loc i hi).1,(loc i hi).2.1⟩
  have first := loc 0 (by omega)
  rw [h₀] at first
  have last := loc (l-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l),show l-1+2=l+1 by omega,h₂,h₃] at last
  -- The open line determines the size at its free end. Give it the seam cap.
  let g := fun i => if i = l then s else G i
  let q := fun i => if i = l then 1 else Q i
  have hlA : A l = s := h₃
  have hzA : A 0 = x := h₁
  have hw' := hw
  simp only [At,seam_groups] at first hw'
  have prev : G (l-1) = c.groups := by
    simp only [G,Nat.sub_add_cancel (by omega : 1 ≤ l),h₂]
  have hlast : ∀ i < l+1, 0 < q i ∧ q i ≤ A i ∧ g i = cd (A i) (q i) := by
    intro i hi
    by_cases he : i = l
    · subst i; simp [q,g,hlA,cd]; omega
    · simp only [q,g,ite_eq_right he]
      exact ⟨(hs₀ i (by omega)).1,(hs₀ i (by omega)).2,rfl⟩
  have hfirst : 2 + G 0 ≤ 2*r := by
    exact hg₀
  have hfirst' : Q 0 ≤ x := (hs₀ _ (by omega)).2.trans_eq hzA
  have block : Blk (2*r) (l+1) d A g q := by
    refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨hp,hq,hg⟩ := hlast i hi
      rw [hg]; exact cd_pos _ _ hp (by omega)
    · intro i hi
      exact (hlast i hi).1.trans_le (hlast i hi).2.1
    · intro i hi; rw [(hlast i hi).2.2]; exact cd_le _ _ (hlast i hi).1
    · intro i hi; exact (hlast i hi).2.1
    · intro i hi
      by_cases e : i+1 = l
      · simp only [g,ite_eq_right (by omega : l-1 ≠ l),
          show i=l-1 by omega,prev,Nat.sub_add_cancel (by omega : 1 ≤ l),ite_true]
        exact hw'.2.2.1
      · simp only [g,ite_eq_right (by omega : i ≠ l),ite_eq_right e]
        exact (loc (i+1) (by omega)).2.2.1
    · simp only [g,Nat.add_sub_cancel,ite_true,ite_eq_right (by omega : 0 ≠ l)]; exact first.2.2.1
    · intro i hi
      simp only [q,ite_eq_right (by omega : i+1 ≠ l)]
      exact (loc (i+1) (by omega)).2.2.2
    · rw [Nat.add_sub_cancel,show l+1-2=l-1 by omega,hlA,hzA]
      simp only [A,Nat.sub_add_cancel (by omega : 1 ≤ l),h₂,q,ite_true]
      exact hw'.2.2.2
    · rw [Nat.add_sub_cancel,hlA]
      simp only [q,ite_eq_right (by omega : 0 ≠ l)]
      exact first.2.2.2
    · have := (hs₀ 0 (by omega)).1; omega
    · simp only [q,ite_eq_right (by omega : 0 ≠ l)]; omega
    · simpa [g,show 0 ≠ l by omega]
    · simpa [g] using hs'
  subst d
  refine refute hr ht (by omega : 2 ≤ l+1) block.good (fun i => by simp) ?_
  have eq : (∑ i ∈ range (l+1), A (i%(l+1))) = ∑ i ∈ range (l+1), A i :=
    sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [eq,sum_range_succ,hlA]
  exact (congrArg (· + s) total).trans_lt loss

end E612.Odd.Stroke
