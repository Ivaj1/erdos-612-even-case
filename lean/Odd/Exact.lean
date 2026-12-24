import Odd.Core

/-!
In any true case, even a single finite graph with n < rt(D+1) is impossible.
Close its BFS word by a single edge, repeat and apply the hub bound.
This is a separate strengthening of the asymptotic statement.
-/
namespace E612.Odd
open Erdos612 Finset
variable {W d k r t : ℕ}

theorem loop_bound (hr : 2 ≤ r) (ht : 0 < t) (claim : Claim r (t*(3*r-1)))
    (hw : r*t*(t*(3*r-1)) ≤ W)
    {a : State W (t*(3*r-1))} {l n : ℕ} (u : Path (2*r) a a l n) :
    r*t*l ≤ n := by
  let d := t*(3*r-1)
  let p := r*t
  have hd : 0 < d := Nat.mul_pos ht (by omega)
  have hp : 0 < p := Nat.mul_pos (by omega) ht
  have hW : d ≤ W := (Nat.le_mul_of_pos_left d hp).trans hw
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin W))) (n := d)
    (by simpa using hW)
  let m := budget d p+1
  have h₁ := path_bound s hs hd (by omega) hw (fun _ _ q => hub_bound hr ht claim s hs q)
    (u.power m)
  by_contra! h
  have h₂ : m*n+m ≤ r*t*(m*l) := by
    rw [← Nat.mul_succ,mul_left_comm]
    exact Nat.mul_le_mul_left m h
  change p*(m*l) ≤ m*n+budget d p at h₁
  change m*n+m ≤ p*(m*l) at h₂
  unfold m at *
  omega

theorem steps_path (a : ℕ → State W d) (L : ℕ)
    (h : ∀ i < L, Step k (a i) (a (i+1))) :
    Path k (a 0) (a L) L (∑ i ∈ range L, (a i).size) := by
  induction L with
  | zero => rw [sum_range_zero]; exact .nil _
  | succ i ih =>
    rw [sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).join (Path.one (h i (Nat.lt_succ_self i)))

/-- Join the last BFS layer to the root of the next copy by a single edge. -/
theorem seam {a b : State W d} (hk : 2 ≤ k)
    (hs : 0 < a.size) (ht : b.size = 1) (back : ∀ j ∈ b.cells, b.back j = 0)
    (deg : ∀ i ∈ a.cells, d ≤ a.back i + (a.inside i).card)
    (clq : ∀ s, a.complete s → s.card ≤ k) : Step k a b := by
  obtain ⟨x,hx⟩ := card_pos.mp hs
  let X : Mat W := fun i _ => decide (i=x)
  refine ⟨X,hs,by omega,?_,?_,?_⟩
  · intro i hi
    exact (deg i hi).trans (Nat.le_add_right _ _)
  · intro j hj
    rw [back j hj]
    exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simp [X]⟩⟩,Nat.zero_le _⟩
  · intro u v hu hv all
    have cnt : v.card ≤ 1 := (card_le_card hv.1).trans_eq ht
    rcases v.eq_empty_or_nonempty with e|⟨j,hj⟩
    · simpa [e] using clq u hu
    · have bound : u.card ≤ 1 := card_le_one.mpr (by
        intro y hy z hz
        have e : y = x := of_decide_eq_true (all y hy j hj)
        have e' : z = x := of_decide_eq_true (all z hz j hj)
        exact e.trans e'.symm)
      omega

theorem exact_diameter (hr : 2 ≤ r) (ht : 0 < t) (claim : Claim r (t*(3*r-1)))
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hcl : G.CliqueFree (2*r+1)) (hδ : G.minDegree = t*(3*r-1)) :
    r*t*(G.diam+1) ≤ Fintype.card V := by
  classical
  let d := t*(3*r-1)
  let W := Fintype.card V + r*t*d
  let D := G.diam
  obtain ⟨x,y,w,hw,hgeo⟩ := exists_diametral_walk G hc
  let S := bfsLayer G x
  choose s f codes using fun i => label x (S i) W
  have lab : ∀ i, (s i).image (f i) = S i ∧ Set.InjOn (f i) (s i) :=
    fun i => codes i ((card_le_univ _).trans (Nat.le_add_right _ _))
  let a := fun i => encode G (s i) (f i) (bfsPrevLayer G x i) d
  have size : ∀ i, (a i).size = (S i).card := fun i =>
    (card_image_iff.mpr (lab i).2).symm.trans (congrArg Finset.card (lab i).1)
  have pos : ∀ i ≤ D, (S i).Nonempty :=
    fun _ hi => bfsLayer_nonempty_of_diametral w hw hgeo hi
  have step : ∀ i < D, Step (2*r) (a i) (a (i+1)) := fun i hi =>
    code_step G x i hc hcl hδ (lab i) (lab _) (pos i hi.le) (pos _ hi)
  have last : Step (2*r) (a D) (a 0) := by
    apply seam (by omega)
    · rw [size]; exact card_pos.mpr (pos _ le_rfl)
    · rw [size]; simp [S,bfsLayer_zero hc]
    · intro j _
      simp [a,encode,State.back,nbr]
    · intro j hj
      have hv : f D j ∈ S D := (lab D).1 ▸ mem_image_of_mem _ hj
      have bound := (G.minDegree_le_degree (f D j)).trans (deg_split G x D hv)
      rw [hδ,bfsLayer_eq_empty_of_diam_lt hc x (show G.diam < D+1 by exact Nat.lt_succ_self _)] at bound
      have eq : (a D).inside j = (s D).filter (fun u => G.Adj (f D j) (f D u)) := by
        ext u
        rw [State.inside,mem_filter,mem_filter]
        simp only [a,State.cells,State.inner,encode,decide_eq_true_eq]
        exact and_congr_right fun _ => ⟨fun h => h.2.1,
          fun h => ⟨fun e => h.ne (congrArg (f D) e),h,h.symm⟩⟩
      rw [eq,label_count G (lab D)]
      have empty : nbr G ∅ (f D j) = ∅ := by simp [nbr]
      rw [empty,card_empty,add_zero] at bound
      change d ≤ min d (nbr G (bfsPrevLayer G x D) (f D j)).card +
        (nbr G (S D) (f D j)).card
      change d ≤ (nbr G (bfsPrevLayer G x D) (f D j)).card +
        (nbr G (S D) (f D j)).card at bound
      omega
    · intro u hu
      cases hD : D with
      | zero =>
        have sz : (a D).size = 1 := by rw [hD,size]; simp [S,bfsLayer_zero hc]
        have := (card_le_card hu.1).trans_eq sz
        omega
      | succ i =>
        obtain ⟨X,he⟩ := step i (by omega)
        rw [hD] at hu
        simpa using he.2.2.2.2 ∅ u (State.empty _) hu (by simp)
  have path := (steps_path a D step).join (Path.one last)
  have bound := loop_bound hr ht claim (by change r*t*d ≤ W; unfold W; omega) path
  rw [← sum_range_succ] at bound
  simp only [size] at bound
  exact bound.trans_eq (sum_bfsLayer_card hc x)

end E612.Odd
