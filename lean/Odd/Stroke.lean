import Odd.Blocks

/-! A period made of runs of triples.  A boundary stores the previous
layer and only the size of the next layer.  This permits changes of
slope without requiring any class assignment to persist to the next run. -/
namespace E612.Odd.Stroke
open Finset

structure Tile where
  size : ℕ
  cap : ℕ

def Tile.groups (a : Tile) := cd a.size a.cap

def At (k d : ℕ) (c a : Tile) (b : ℕ) : Prop :=
  0 < a.cap ∧ a.cap ≤ a.size ∧ c.groups + a.groups ≤ k ∧
    d + a.cap ≤ c.size + a.size + b

variable {k d l m n z : ℕ} {x y : ℕ} {a b c e : Tile}

inductive Line (k d : ℕ) : Tile → ℕ → Tile → ℕ → ℕ → ℕ → Prop
  | nil (c : Tile) (x : ℕ) : Line k d c x c x 0 0
  | cons {c a e : Tile} {x y l n : ℕ} : At k d c a x → Line k d a x e y l n →
      Line k d c a.size e y (l+1) (a.size+n)

theorem Line.join {z₂ : ℕ} (h : Line k d c x a y l n) (j : Line k d a y e z m z₂) :
    Line k d c x e z (l+m) (n+z₂) := by
  induction h with
  | nil => simpa using j
  | cons h _ ih => rw [Nat.succ_add,Nat.add_assoc]; exact .cons h (ih j)

theorem Line.get (h : Line k d c x e y l n) :
    ∃ F : ℕ → Tile, F 0 = c ∧ (F 1).size = x ∧ F l = e ∧ (F (l+1)).size = y ∧
      (∀ i < l, At k d (F i) (F (i+1)) (F (i+2)).size) ∧
      (∑ i ∈ range l, (F (i+1)).size) = n := by
  induction h with
  | nil c x =>
    refine ⟨fun i => if i = 0 then c else ⟨x,1⟩,?_⟩
    simp
  | @cons c a e x y l n H _ ih =>
    obtain ⟨F,h₀,h₁,h₂,h₃,loc,total⟩ := ih
    refine ⟨fun i => Nat.casesOn (motive := fun _ => Tile) i c F,rfl,by simpa using congrArg Tile.size h₀,h₂,h₃,?_,?_⟩
    · rintro (_|i) hi
      · change At k d c (F 0) (F 1).size
        rwa [h₀,h₁]
      · exact loc i (by omega)
    · rw [sum_range_succ']
      change (∑ i ∈ range l, (F (i+1)).size) + (F 0).size = _
      rw [total,h₀,Nat.add_comm]

theorem ceil_le {a q g : ℕ} (hq : 0 < q) (h : a ≤ g*q) : cd a q ≤ g := by
  unfold cd
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hq,Nat.succ_mul]
  omega

theorem ceil_pair {a b u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : a*v + b*u + u*v ≤ k*u*v) : cd a u + cd b v ≤ k := by
  have e : cd a u * u < a+u := by
    unfold cd; have := Nat.div_mul_le_self (a+u-1) u; omega
  have f : cd b v * v < b+v := by
    unfold cd; have := Nat.div_mul_le_self (b+v-1) v; omega
  by_contra! hh
  nlinarith only [h,Nat.mul_lt_mul_of_pos_right e hv,Nat.mul_lt_mul_of_pos_right f hu,
    Nat.mul_le_mul_right (u*v) (show k+1 ≤ cd a u + cd b v by omega)]

def seam (s : ℕ) : Tile := ⟨s,1⟩
@[simp] theorem seam_groups (s : ℕ) : (seam s).groups = s := by simp [seam,Tile.groups,cd]

theorem close {r t s : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (hd : d = t*(3*r-1))
    (h : Line (2*r) d (seam s) x c s l n) (hl : 2 ≤ l)
    (hs : 2 ≤ s) (hs' : s+2 ≤ 2*r) (hx : 2*x ≤ d)
    (hw : At (2*r) d c (seam s) x) (loss : n+s < r*t*(l+1)) :
    ¬Claim r (t*(3*r-1)) := by
  obtain ⟨F,h₀,h₁,h₂,h₃,loc,total⟩ := h.get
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
    have : s + G 0 ≤ 2*r := first.2.2.1
    omega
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
