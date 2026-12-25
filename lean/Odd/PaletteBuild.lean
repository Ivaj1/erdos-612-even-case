import Odd.PaletteLetters

/-! Alternating ends of the palette give a connected realisation.
Two extra layers of two colours and a pendant star enforce the exact minimum. -/
namespace E612.Odd.Palette
open Finset
variable {d k i j l c : ℕ} {F : ℕ → Letter d}

def Valid (k l : ℕ) (F : ℕ → Letter d) : Prop :=
  ∀ i < l, Legal k (F i) (F (i+1)) (F (i+2))

def units (k l : ℕ) (F : ℕ → Letter d) := ∑ i ∈ range l, mass k (F (i+1))

def spike (d c j : ℕ) := if j = c then d else 0
def hub (k d j : ℕ) := spike d 0 j + spike d (k-1) j
def pad (k l : ℕ) (F : ℕ → Letter d) (i : ℕ) : ℕ → ℕ :=
  if i=0 then spike 1 0 else if i=1 then spike d 0 else
  if i=2 ∨ l+3 ≤ i then hub k d else cell (F (i-2))
def orient (k i c : ℕ) := if i%2=0 then c else k-1-c
def row (k l : ℕ) (F : ℕ → Letter d) (i c : ℕ) :=
  pad k l F i (orient k i c)

theorem inside (hc : c < k) (i : ℕ) : orient k i c < k := by
  unfold orient; split <;> omega

theorem opposite (hc : c < k) (i : ℕ) :
    orient k (i+1) c = k-1-orient k i c := by
  unfold orient; split_ifs <;> omega

theorem mid (F : ℕ → Letter d) (k : ℕ) (hi : i < l) :
    pad k l F (i+3) = cell (F (i+1)) := by
  unfold pad
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    show i+3-2=i+1 by omega]

theorem normal (k l : ℕ) (F : ℕ → Letter d) (i : ℕ) :
    lsz k (row k l F) i = ∑ c ∈ range k, pad k l F i c := by
  unfold lsz row orient
  by_cases h : i%2=0
  · simp [h]
  · simp only [ite_eq_right h]
    exact sum_range_reflect _ _

theorem near (l : ℕ) (F : ℕ → Letter d) (hc : c < k) (h : i ≤ j+1 ∧ j ≤ i+1) :
    cnb k (row k l F) i c j = rest k (pad k l F j) (orient k j c) := by
  have h₁ := cnb_near k (row k l F) i c j hc h
  rw [normal,row] at h₁
  exact Nat.add_right_cancel (h₁.trans (rest_add (inside hc j)).symm)

theorem sum_spike (d : ℕ) (hc : c < k) : (∑ j ∈ range k, spike d c j) = d := by
  simp [spike,hc]

theorem sum_hub (d : ℕ) (hk : 2 ≤ k) : (∑ j ∈ range k, hub k d j) = 2*d := by
  unfold hub
  rw [sum_add_distrib,sum_spike _ (by omega),sum_spike _ (by omega)]
  omega

theorem total (l : ℕ) (F : ℕ → Letter d) (hk : 2 ≤ k) :
    Fintype.card (Wx (l+4) k (row k l F)) = units k l F + (5*d+1) := by
  rw [card_Wx,sum_range_succ,sum_range_succ',sum_range_succ',sum_range_succ']
  have e : (∑ i ∈ range l, lsz k (row k l F) (i+3)) = units k l F := by
    apply sum_congr rfl
    intro i hi
    rw [normal,mid F k (mem_range.mp hi)]
    rfl
  have s : lsz k (row k l F) 0 = 1 := by
    rw [normal,show pad k l F 0 = spike 1 0 by simp [pad],sum_spike _ (by omega)]
  have a : lsz k (row k l F) 1 = d := by
    rw [normal,show pad k l F 1 = spike d 0 by simp [pad],sum_spike _ (by omega)]
  have b : lsz k (row k l F) 2 = 2*d := by
    rw [normal,show pad k l F 2 = hub k d by simp [pad],sum_hub _ hk]
  have z : lsz k (row k l F) (l+3) = 2*d := by
    rw [normal,show pad k l F (l+3) = hub k d by simp [pad],sum_hub _ hk]
  rw [e,s,a,b,z]
  omega

theorem anchor (hk : 2 ≤ k) (hd : 0 < d) (h : Valid k l F) (i : ℕ) :
    0 < row k l F i (orient k i 0) := by
  rw [row,show orient k i (orient k i 0)=0 by unfold orient; split_ifs <;> omega]
  by_cases e : 3 ≤ i ∧ i < l+3
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+3 := ⟨i-3,by omega⟩
    rw [mid F k (by omega)]
    exact (h j (by omega)).1
  unfold pad
  split_ifs <;> first | omega | simp [hub,spike,hd]

theorem spine {L : ℕ} (a : ℕ → ℕ → ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L)
    (h : ∀ i, 0 < a i (orient k i 0)) :
    (CG L k a).Connected ∧ L ≤ (CG L k a).diam+1 := by
  let z : Fin L → Wx L k a := fun i =>
    ⟨i,⟨orient k i 0,inside (by omega) i⟩,⟨0,h i⟩⟩
  let root := z ⟨0,by omega⟩
  have path : ∀ i : Fin L, (CG L k a).Reachable root (z i) := by
    rintro ⟨i,hi⟩
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have hadj : (CG L k a).Adj (z ⟨i,by omega⟩) (z ⟨i+1,hi⟩) := by
        change (i ≤ i+1+1 ∧ i+1 ≤ i+1) ∧ orient k i 0 ≠ orient k (i+1) 0
        unfold orient; split_ifs <;> omega
      exact (ih (by omega)).trans hadj.reachable
  have all : ∀ u, (CG L k a).Reachable root u := by
    intro u
    by_cases e : orient k u.1 0 ≠ u.2.1.val
    · have hadj : (CG L k a).Adj (z u.1) u := ⟨⟨Nat.le_succ _,Nat.le_succ _⟩,e⟩
      exact (path _).trans hadj.reachable
    · let j : Fin L := ⟨if u.1.val=0 then 1 else u.1.val-1,by split_ifs <;> omega⟩
      have hadj : (CG L k a).Adj (z j) u := by
        change (j.val ≤ u.1.val+1 ∧ u.1.val ≤ j.val+1) ∧ orient k j.val 0 ≠ u.2.1.val
        rw [← not_ne_iff.mp e]
        have eq : j.val+1=u.1.val ∨ u.1.val+1=j.val := by
          simp only [j]; split <;> omega
        have diff (m : ℕ) : orient k m 0 ≠ orient k (m+1) 0 := by
          unfold orient; split_ifs <;> omega
        refine ⟨by omega,?_⟩
        rcases eq with h'|h'
        · conv => rhs; rw [← h']
          exact diff _
        · conv => lhs; rw [← h']
          exact (diff _).symm
      exact (path _).trans hadj.reachable
  have : Nonempty (Wx L k a) := ⟨root⟩
  have hc : (CG L k a).Connected :=
    SimpleGraph.Connected.mk fun u v => (all u).symm.trans (all v)
  let last := z ⟨L-1,by omega⟩
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist root last
  have move := cwalk_len _ _ _ q
  change L-1 ≤ 0 + q.length at move
  have := SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hc)
    (u:=root) (v:=last)
  exact ⟨hc,by omega⟩

end E612.Odd.Palette
