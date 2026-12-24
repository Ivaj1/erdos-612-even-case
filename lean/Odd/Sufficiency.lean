import Odd.States
import Odd.Kitamura

/-! Coding the BFS layers of a diametral path.
Oversized layers pay for their two incident transitions in full. -/
namespace E612.Odd
open Finset Erdos612
variable {W d k p r t : ℕ} {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem label (x : V) (S : Finset V) (W : ℕ) :
    ∃ (s : Finset (Fin W)) (f : Fin W → V),
      S.card ≤ W → s.image f = S ∧ Set.InjOn f s := by
  by_cases h : S.card ≤ W
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin W) (by simpa using h)
    let f := Function.extend e (fun v => v.val) (fun _ => x)
    have val : ∀ v, f (e v) = v.val := fun v => e.injective.extend_apply _ _ _
    refine ⟨univ.image e, f, fun _ => ⟨?_,?_⟩⟩
    · ext v
      rw [image_image,mem_image]
      constructor
      · rintro ⟨a,_,rfl⟩
        simp only [Function.comp_apply,val]; exact a.property
      · intro hv; exact ⟨⟨v,hv⟩,mem_univ _,val _⟩
    · intro a ha b hb eq
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      obtain ⟨v,_,rfl⟩ := mem_image.mp hb
      rw [val,val] at eq
      exact congrArg e (Subtype.ext eq)
  · exact ⟨∅,fun _ => x,fun e => (h e).elim⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]
def nbr (s : Finset V) (x : V) := s.filter (G.Adj x)
def encode (s : Finset (Fin W)) (f : Fin W → V) (prev : Finset V) (d : ℕ) : State W d :=
  (s,fun i j => decide (G.Adj (f i) (f j)),
     fun i => ⟨min d (nbr G prev (f i)).card, Nat.lt_succ_of_le (min_le_left _ _)⟩)

omit [Fintype V] in
theorem label_count {s : Finset (Fin W)} {f : Fin W → V} {S : Finset V}
    (h : s.image f = S ∧ Set.InjOn f s) (v : V) :
    (s.filter (fun i => G.Adj v (f i))).card = (nbr G S v).card := by
  rw [nbr,← h.1,filter_image]
  exact (card_image_iff.mpr (h.2.mono (by exact_mod_cast filter_subset _ _))).symm

theorem deg_split (x : V) (i : ℕ) {v : V} (hv : v ∈ bfsLayer G x i) :
    G.degree v ≤ (nbr G (bfsPrevLayer G x i) v).card +
      (nbr G (bfsLayer G x i) v).card + (nbr G (bfsLayer G x (i+1)) v).card := by
  have sub : G.neighborFinset v ⊆ nbr G (bfsPrevLayer G x i) v ∪
      nbr G (bfsLayer G x i) v ∪ nbr G (bfsLayer G x (i+1)) v := by
    intro y hy
    have he := (G.mem_neighborFinset v y).mp hy
    have hh := neighborFinset_subset_left_three G x i hv hy
    simp only [mem_union,nbr,mem_filter,he,and_true] at hh ⊢
    exact hh
  rw [← G.card_neighborFinset_eq_degree]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem prev_pos (hc : G.Connected) (x : V) (i : ℕ) {v : V} (hv : v ∈ bfsLayer G x (i+1)) :
    0 < (nbr G (bfsLayer G x i) v).card := by
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist x v
  rw [mem_bfsLayer] at hv
  have he := w.adj_getVert_succ (show i < w.length by omega)
  rw [show i+1 = w.length by omega, w.getVert_length] at he
  exact card_pos.mpr ⟨w.getVert i,mem_filter.mpr ⟨(mem_bfsLayer _ _ _ _).mpr
    (dist_getVert_eq_of_length_eq_dist hc w hw (by omega)),he.symm⟩⟩

theorem code_step {s t : Finset (Fin W)} {f g : Fin W → V} (x : V) (i : ℕ)
    (hc : G.Connected) (hcl : G.CliqueFree (k+1)) (hδ : G.minDegree = d)
    (hs : s.image f = bfsLayer G x i ∧ Set.InjOn f s)
    (ht : t.image g = bfsLayer G x (i+1) ∧ Set.InjOn g t)
    (hs' : (bfsLayer G x i).Nonempty) (ht' : (bfsLayer G x (i+1)).Nonempty) :
    Step k (encode G s f (bfsPrevLayer G x i) d) (encode G t g (bfsPrevLayer G x (i+1)) d) := by
  let X : Mat W := fun a b => decide (G.Adj (f a) (g b))
  have ms : ∀ a ∈ s, f a ∈ bfsLayer G x i :=
    fun a ha => hs.1 ▸ mem_image_of_mem f ha
  have mt : ∀ b ∈ t, g b ∈ bfsLayer G x (i+1) :=
    fun b hb => ht.1 ▸ mem_image_of_mem g hb
  refine ⟨X,card_pos.mpr (image_nonempty.mp (hs.1.symm ▸ hs')),
    card_pos.mpr (image_nonempty.mp (ht.1.symm ▸ ht')),?_,?_,?_⟩
  · intro a ha
    have eq : (encode G s f (bfsPrevLayer G x i) d).inside a =
        s.filter (fun b => G.Adj (f a) (f b)) := by
      ext j
      rw [State.inside,mem_filter,mem_filter]
      simp only [State.cells,State.inner,encode,decide_eq_true_eq]
      exact and_congr_right fun _ => ⟨fun h => h.2.1,
        fun h => ⟨fun e => h.ne (congrArg f e),h,h.symm⟩⟩
    have eq' : (encode G t g (bfsPrevLayer G x (i+1)) d).outgoing X a =
        t.filter (fun b => G.Adj (f a) (g b)) := by
      simp [State.outgoing,State.cells,encode,X]
    rw [eq,eq',label_count G hs,label_count G ht]
    have hdeg := (G.minDegree_le_degree (f a)).trans (deg_split G x i (ms a ha))
    rw [hδ] at hdeg
    change d ≤ min d (nbr G (bfsPrevLayer G x i) (f a)).card + _ + _
    omega
  · intro b hb
    have eq : (encode G s f (bfsPrevLayer G x i) d).incoming X b =
        s.filter (fun a => G.Adj (g b) (f a)) := by
      ext a
      simp only [State.incoming,X,encode,State.cells,mem_filter,decide_eq_true_eq]
      exact and_congr_right fun _ => ⟨fun h => h.symm,fun h => h.symm⟩
    rw [eq,label_count G hs,bfsPrevLayer_succ]
    exact ⟨prev_pos G hc x i (mt b hb),min_le_right _ _⟩
  · intro u v hu hv hh
    have us : u ⊆ s := hu.1
    have vt : v ⊆ t := hv.1
    have hu' : u.image f ⊆ bfsLayer G x i := hs.1 ▸ image_mono f us
    have hv' : v.image g ⊆ bfsLayer G x (i+1) := ht.1 ▸ image_mono g vt
    have dis := Disjoint.mono hu' hv' (bfsLayer_disjoint G x (by omega))
    have clique : G.IsClique (↑(u.image f ∪ v.image g) : Set V) := by
      intro a ha b hb ab
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb <;>
        obtain ⟨a,ma,rfl⟩ := mem_image.mp ha <;> obtain ⟨b,mb,rfl⟩ := mem_image.mp hb
      · exact of_decide_eq_true (hu.2 a ma b mb (fun e => ab (congrArg f e))).2.1
      · exact of_decide_eq_true (hh a ma b mb)
      · exact (show G.Adj (f b) (g a) from of_decide_eq_true (hh b mb a ma)).symm
      · exact of_decide_eq_true (hv.2 a ma b mb (fun e => ab (congrArg g e))).2.1
    have eq : (u.image f ∪ v.image g).card = u.card + v.card := by
      rw [card_union_of_disjoint dis,card_image_iff.mpr (hs.2.mono us),
        card_image_iff.mpr (ht.2.mono vt)]
    by_contra! larger
    obtain ⟨z,hz,sz⟩ := exists_subset_card_eq
      (show k+1 ≤ (u.image f ∪ v.image g).card by omega)
    exact hcl z ⟨clique.subset (by exact_mod_cast hz),sz⟩


theorem count_bound (hc : G.Connected) (hcl : G.CliqueFree (k+1)) (hδ : G.minDegree = d)
    (pass : Pass k d p) :
    p*G.diam ≤ Fintype.card V + (budget d p + p) := by
  obtain ⟨x,y,w,hw,hgeo⟩ := exists_diametral_walk G hc
  let W := width d p
  let S := bfsLayer G x
  choose s f hsf using (fun i => label x (S i) W)
  let a := fun i => encode G (s i) (f i) (bfsPrevLayer G x i) d
  have pos : ∀ i ≤ G.diam, (S i).Nonempty :=
    fun _ hi => bfsLayer_nonempty_of_diametral w hw hgeo hi
  have sz : ∀ i, (S i).card ≤ W → (a i).size = (S i).card := by
    intro i hi
    have hh := hsf i hi
    exact (card_image_iff.mpr hh.2).symm.trans (congrArg Finset.card hh.1)
  obtain ⟨φ,hφ⟩ := pass
  let q := fun i => if (S i).card ≤ W then (φ (a i)).val else budget d p + p
  have cap : ∀ i, q i ≤ budget d p + p := by
    intro i
    have := (φ (a i)).isLt
    dsimp only [q]
    split <;> omega
  have link : ∀ i < G.diam, q i + p ≤ (S i).card + q (i+1) := by
    intro i hi
    by_cases hi' : (S i).card ≤ W
    · dsimp only [q]
      rw [ite_eq_left hi']
      split
      next hj =>
        have link : Step k (a i) (a (i+1)) :=
          code_step G x i hc hcl hδ (hsf i hi') (hsf (i+1) hj) (pos i hi.le) (pos _ hi)
        have b := hφ _ _ link
        rwa [sz i hi'] at b
      next =>
        have := (φ (a i)).isLt
        omega
    · have := cap i
      unfold W width at hi'
      omega
  have all : ∀ j ≤ G.diam, p*j ≤ (∑ i ∈ range j, (S i).card) + q j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := link j hj
      rw [sum_range_succ,Nat.mul_succ]
      omega
  have tot : (∑ i ∈ range (G.diam+1), (S i).card) = Fintype.card V :=
    sum_bfsLayer_card hc x
  rw [sum_range_succ] at tot
  have := all G.diam le_rfl
  have := cap G.diam
  omega

theorem sufficient (hr : 2 ≤ r) (ht : 0 < t) (h : Pass (2*r) (t*(3*r-1)) (r*t)) :
    Claim r (t*(3*r-1)) := by
  let p := r*t
  let B := budget (t*(3*r-1)) p + p
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p from Nat.mul_pos (by omega) ht)
  refine ⟨(B:ℝ)/p,?_⟩
  intro V _ H _ hc hcl hδ
  classical
  have bound : p*H.diam ≤ Fintype.card V + B := count_bound H hc hcl hδ h
  rw [factor hr ht,← add_div,le_div_iff₀ hp,mul_comm]
  exact_mod_cast bound

/-- The known K₅ case, via Kitamura's stronger inequality. -/
theorem kitamura (ht : 0 < t) : Claim 2 (t*(3*2-1)) := by
  refine ⟨0,?_⟩
  intro V _ H _ hc hcl hδ
  classical
  have hh := k5_free_exact_bound H hc hcl
  rw [hδ] at hh
  have hp : (0:ℝ) < ↑(2*t : ℕ) := by positivity
  rw [factor (by decide) ht,add_zero,le_div_iff₀ hp]
  norm_num at hh ⊢
  linarith

end E612.Odd
