import Odd.Wrap
import Odd.Tally
import Odd.Necessary

/-! Bounds on individual graphs, using their own distance layers. -/
namespace E612.Odd.Scalar
open Erdos612 Palette Finset
variable {r t d U : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)

noncomputable def levels := wrap (G.diam+1) (size G x)
noncomputable def events (d U : ℕ) :=
  tally d U (G.diam+1) (levels G x) (excess d (G.diam+1) (levels G x))

omit [DecidableRel G.Adj] in
theorem order (hc : G.Connected) :
    ∑ i ∈ range (G.diam+1), levels G x i = Fintype.card V := by
  rw [← sum_bfsLayer_card hc x]
  exact sum_congr rfl fun i hi => by simp [levels,wrap,size,Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem bfs_word (hc : G.Connected) (hk : G.CliqueFree (2*r+1)) (hδ : G.minDegree=d)
    (live : ∀ i ≤ G.diam, (bfsLayer G x i).Nonempty) :
    Word (2*r) d (G.diam+1) (levels G x) (excess d (G.diam+1) (levels G x)) := by
  apply wrap_word (by omega) (by simp [size])
  · intro i hi;simp [size,bfsLayer_eq_empty_of_diam_lt hc x hi]
  · intro i hi;simpa [size] using card_pos.mpr (live i (by omega))
  · intro i _
    have h := bfs_pivot G x hk hδ (i+1)
    rw [Nat.add_sub_cancel] at h
    exact h

theorem counted (hc : G.Connected) (hk : G.CliqueFree (2*r+1)) (hδ : G.minDegree=d)
    (live : ∀ i ≤ G.diam, (bfsLayer G x i).Nonempty) (hr : 2 ≤ r) (hd : d=t*(3*r-1))
    (lo : 0 < U) (hi : U ≤ 16) (dd : 2*r*U ≤ d) :
    (r+1)*(r*t*(G.diam+1)) ≤ (r+1)*Fintype.card V + r*t*events G x d U ∧
    3*events G x d U ≤ G.diam+1 := by
  have w := bfs_word G x hc hk hδ live
  have q := w.count hr hd lo hi dd
  rw [order G x hc] at q
  exact ⟨q,w.sparse U⟩

omit [DecidableEq V] in
theorem individual (hc : G.Connected) (hk : G.CliqueFree (2*r+1)) (hδ : G.minDegree=d)
    (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1)) :
    (3*r+2)*(r*t*(G.diam+1)) ≤ (3*r+3)*Fintype.card V := by
  classical
  obtain ⟨x,y,w,hw,geo⟩ := exists_diametral_walk G hc
  have bound : 2*r*1 ≤ d := by
    rw [hd]
    exact le_trans (show 2*r*1 ≤ 3*r-1 by omega) (Nat.le_mul_of_pos_left _ ht)
  obtain ⟨a,b⟩ := counted G x hc hk hδ
    (fun _ hi => bfsLayer_nonempty_of_diametral w hw geo hi) hr hd (by decide) (by decide) bound
  linarith only [a,Nat.mul_le_mul_left (r*t) b]

theorem residual (hc : G.Connected) (hk : G.CliqueFree (2*r+1)) (hδ : G.minDegree=d)
    (hr : 17 ≤ r) (ht : 5 ≤ t) (ht' : t ≤ 9) (hd : d=t*(3*r-1)) :
    ∃ x : V, (r+1)*(r*t*(G.diam+1)) ≤ (r+1)*Fintype.card V + r*t*events G x d (cutoff t) ∧
      3*events G x d (cutoff t) ≤ G.diam+1 ∧
      (events G x d (cutoff t) ≤ r+1 → r*t*G.diam ≤ Fintype.card V) := by
  obtain ⟨x,y,w,hw,geo⟩ := exists_diametral_walk G hc
  obtain ⟨lo,hi,dd⟩ := admissible hr ht ht' hd
  obtain ⟨a,b⟩ := counted G x hc hk hδ
    (fun _ hi => bfsLayer_nonempty_of_diametral w hw geo hi) (by omega) hd lo hi dd
  refine ⟨x,a,b,?_⟩
  intro h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r+1 by omega)
  linarith only [a,Nat.mul_le_mul_left (r*t) h]

end E612.Odd.Scalar
