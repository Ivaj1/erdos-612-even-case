import Odd.PaletteLetters

/-! Every BFS decomposition gives a word of no greater mass. -/
namespace E612.Odd.Palette
open Erdos612 Finset
variable {r t d k p : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)

omit [Fintype V] [DecidableEq V] in
theorem complement (S : Finset V) (v : V) :
    (nbr G S v).card + (missed G S v).card = S.card :=
  card_filter_add_card_filter_not (G.Adj v)

noncomputable def size (i : ℕ) := (bfsPrevLayer G x i).card
noncomputable def slack (d i : ℕ) :=
  size G x (i-1) + size G x i + size G x (i+1) - d
noncomputable def letter (d i : ℕ) := code (size G x i) (slack G x d i) d

theorem local_degree (hδ : G.minDegree = d) (i : ℕ) :
    localBound G (bfsPrevLayer G x (i-1)) (bfsPrevLayer G x i)
      (bfsPrevLayer G x (i+1)) (slack G x d i) := by
  intro v h
  cases i with
  | zero => simp at h
  | succ i =>
    rw [bfsPrevLayer_succ] at h
    have hd := (G.minDegree_le_degree v).trans (deg_split G x i h)
    rw [hδ] at hd
    have := complement G (bfsPrevLayer G x i) v
    have := complement G (bfsLayer G x i) v
    have := complement G (bfsLayer G x (i+1)) v
    simp only [slack,size,Nat.add_sub_cancel,bfsPrevLayer_succ]
    omega

theorem bfs_pivot (hk : G.CliqueFree (k+1)) (hδ : G.minDegree = d) (i : ℕ) :
    Pivot k (size G x (i-1)) (size G x i) (size G x (i+1))
      (slack G x d (i-1)) (slack G x d i) (slack G x d (i+1)) := by
  have ht : ∀ j, tight G (bfsPrevLayer G x j) (slack G x d j) := by
    intro j v hv
    have := local_degree G x hδ j v hv
    omega
  exact pivot G hk (ht _) (ht _) (local_degree G x hδ i)

theorem bfs_legal (hk : G.CliqueFree (k+1)) (hδ : G.minDegree = d) (hd : 0 < d)
    (i : ℕ) (pos : (bfsLayer G x i).Nonempty) :
    Legal k (letter G x d i) (letter G x d (i+1)) (letter G x d (i+2)) := by
  have h : ∀ j, size G x j ≤ d + slack G x d j := by intro j; unfold slack; omega
  obtain ⟨v,hv⟩ := id pos
  have bound := (G.minDegree_le_degree v).trans (deg_split G x i hv)
  rw [hδ] at bound
  have := complement G (bfsPrevLayer G x i) v
  have := complement G (bfsLayer G x i) v
  have := complement G (bfsLayer G x (i+1)) v
  refine legal hd ?_ (h i) (h (i+1)) (h (i+2)) ?_
    (bfs_pivot G x hk hδ i) (bfs_pivot G x hk hδ (i+1)) (bfs_pivot G x hk hδ (i+2))
  · simpa [size] using card_pos.mpr pos
  · simp only [slack,size,Nat.add_sub_cancel,bfsPrevLayer_succ]
    omega

def Pass (k d p : ℕ) : Prop :=
  ∃ f : Letter d → Letter d → Fin (5*d+2),
    ∀ A B C, Legal k A B C → (f A B).val+p ≤ mass k B + (f B C).val

theorem count (hc : G.Connected) (hk : G.CliqueFree (k+1)) (hδ : G.minDegree = d)
    (hd : 0 < d) (pass : Pass k d p) : p*G.diam ≤ Fintype.card V + (5*d+1) := by
  obtain ⟨x,y,w,hw,hgeo⟩ := exists_diametral_walk G hc
  obtain ⟨f,hf⟩ := pass
  let q := fun i => (f (letter G x d i) (letter G x d (i+1))).val
  have all : ∀ j ≤ G.diam+1, p*j ≤ (∑ i ∈ range j, (bfsLayer G x i).card) + q j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have e : q j+p ≤ mass k (letter G x d (j+1)) + q (j+1) :=
        hf _ _ _ (bfs_legal G x hk hδ hd j (bfsLayer_nonempty_of_diametral w hw hgeo (by omega)))
      have low : mass k (letter G x d (j+1)) ≤ (bfsLayer G x j).card := by
        unfold letter; simpa only [size,bfsPrevLayer_succ] using cost_le (size G x (j+1)) (slack G x d (j+1)) d k
      rw [sum_range_succ,Nat.mul_succ]
      omega
  specialize all (G.diam+1) le_rfl
  rw [sum_bfsLayer_card hc x,Nat.mul_succ] at all
  have : q (G.diam+1) < 5*d+2 := Fin.isLt _
  omega

theorem sufficient (hr : 2 ≤ r) (ht : 0 < t) (pass : Pass (2*r) (t*(3*r-1)) (r*t)) :
    Claim r (t*(3*r-1)) := by
  let B := 5*(t*(3*r-1))+1
  have hp : (0:ℝ) < ↑(r*t : ℕ) := by positivity
  refine ⟨(B:ℝ)/(↑(r*t:ℕ):ℝ),?_⟩
  intro V _ H _ hc hcl hδ
  classical
  have bound : r*t*H.diam ≤ Fintype.card V + B :=
    count H hc hcl hδ (Nat.mul_pos ht (by omega)) pass
  rw [factor hr ht,← add_div,le_div_iff₀ hp,mul_comm]
  exact_mod_cast bound

end E612.Odd.Palette
