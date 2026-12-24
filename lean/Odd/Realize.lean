import Odd.States

/-! Realization of a walk by a finite graph, with no restriction to multipartite layers. -/
namespace E612.Odd
open Finset
variable {W d k : ℕ}

def tag (i : ℕ) (s : Finset (Fin W)) := s.image (Prod.mk i)
@[simp] theorem tag_mem {i j : ℕ} {x : Fin W} {s : Finset (Fin W)} :
    (j,x) ∈ tag i s ↔ j = i ∧ x ∈ s := by simp [tag, eq_comm, and_comm]
@[simp] theorem tag_card (i : ℕ) (s : Finset (Fin W)) : (tag i s).card = s.card :=
  card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2)
theorem separated {i j : ℕ} {s t : Finset (Fin W)} (h : i ≠ j) :
    Disjoint (tag i s) (tag j t) := by
  rw [disjoint_left]
  rintro ⟨u,x⟩ hu hv
  simp at hu hv
  exact h (hu.1.symm.trans hv.1)

variable (F : ℕ → State W d) (X : ℕ → Mat W) (L : ℕ)
def nodes := (range (L+1)).biUnion (fun i => tag i (F i).cells)
abbrev Vertex := ↥(nodes F L)
theorem mem_nodes {i : ℕ} {x : Fin W} :
    (i,x) ∈ nodes F L ↔ i ≤ L ∧ x ∈ (F i).cells := by
  simp [nodes]
theorem node_info (v : Vertex F L) : v.val.1 ≤ L ∧ v.val.2 ∈ (F v.val.1).cells :=
  (mem_nodes F L).mp v.property

theorem order : Fintype.card (Vertex F L) = (∑ i ∈ range (L+1), (F i).size) := by
  rw [Fintype.card_coe, nodes, card_biUnion (by intro i _ j _ h; exact separated h)]
  simp [State.size]

def edge (u v : ℕ × Fin W) : Prop :=
  (u.1 = v.1 ∧ (F u.1).inner u.2 v.2) ∨
  (u.1+1 = v.1 ∧ X u.1 u.2 v.2 = true) ∨
  (v.1+1 = u.1 ∧ X v.1 v.2 u.2 = true)

def graph : SimpleGraph (Vertex F L) where
  Adj u v := edge F X u.val v.val
  symm := ⟨by
    rintro u v (⟨h,e⟩|h|h)
    · exact .inl ⟨h.symm,by rw [← h]; exact State.flip e⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)⟩
  loopless := ⟨by
    rintro u (⟨_,e⟩|⟨h,_⟩|⟨h,_⟩)
    · exact e.1 rfl
    · omega
    · omega⟩

instance : DecidableRel (graph F X L).Adj := fun u v => by
  change Decidable (edge F X u.val v.val)
  unfold edge; infer_instance

theorem graph_clique (hL : 1 ≤ L) (h : ∀ i < L, Link k (F i) (F (i+1)) (X i)) :
    (graph F X L).CliqueFree (k+1) := by
  intro s hs
  obtain ⟨u,hu,hm⟩ := exists_min_image s (fun v => v.val.1)
    (by rw [← card_pos,hs.card_eq]; omega)
  let i := min u.val.1 (L-1)
  have hi : i < L := by unfold i; omega
  have loc : ∀ v ∈ s, v.val.1 = i ∨ v.val.1 = i+1 := by
    intro v hv
    have ht := (node_info F L v).1
    have ht' := (node_info F L u).1
    have hh := hm v hv
    dsimp [i] at *
    by_cases e : u = v
    · subst v; omega
    · have he : edge F X u.val v.val := hs.isClique (mem_coe.2 hu) (mem_coe.2 hv) e
      rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩ <;> omega
  let t := s.image Subtype.val
  let R := fun j => (F j).cells.filter (fun x => (j,x) ∈ t)
  have pair : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → edge F X a b := by
    intro a ha b hb e
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    exact hs.isClique (mem_coe.2 hv) (mem_coe.2 hw) (fun h => e (congrArg Subtype.val h))
  have full : ∀ j, (F j).complete (R j) := by
    intro j
    refine ⟨filter_subset _ _,?_⟩
    intro a ha b hb hab
    have he := pair (j,a) (mem_filter.mp ha).2 (j,b) (mem_filter.mp hb).2
      (fun h => hab (Prod.mk.inj h).2)
    simpa [edge] using he
  have cross : ∀ x ∈ R i, ∀ y ∈ R (i+1), X i x y = true := by
    intro a ha b hb
    have he := pair (i,a) (mem_filter.mp ha).2 (i+1,b) (mem_filter.mp hb).2 (by simp)
    simpa [edge, show i+1+1 ≠ i by omega] using he
  have hcard := (h i hi).2.2.2.2 _ _ (full i) (full (i+1)) cross
  have sub : t ⊆ tag i (R i) ∪ tag (i+1) (R (i+1)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have hR : v.val.2 ∈ R v.val.1 :=
      mem_filter.mpr ⟨(node_info F L v).2,mem_image_of_mem _ hv⟩
    rcases loc v hv with e|e
    · exact mem_union_left _ (tag_mem.mpr ⟨e, e ▸ hR⟩)
    · exact mem_union_right _ (tag_mem.mpr ⟨e, e ▸ hR⟩)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  unfold t at hh
  rw [card_image_of_injective _ Subtype.val_injective, hs.card_eq, tag_card, tag_card] at hh
  omega

def neighbors (u : Vertex F L) := ((graph F X L).neighborFinset u).image Subtype.val
theorem neighbors_card (u : Vertex F L) :
    (neighbors F X L u).card = (graph F X L).degree u := by
  rw [neighbors, card_image_of_injective _ Subtype.val_injective,
    SimpleGraph.card_neighborFinset_eq_degree]

theorem neighbors_mem (u : Vertex F L) (j : ℕ) (y : Fin W) :
    (j,y) ∈ neighbors F X L u ↔
      j ≤ L ∧ y ∈ (F j).cells ∧ edge F X u.val (j,y) := by
  constructor
  · intro h
    obtain ⟨v,hv,e⟩ := mem_image.mp h
    have hn := v.property
    have he : edge F X u.val v.val := (SimpleGraph.mem_neighborFinset (graph F X L) u _).mp hv
    rw [e] at hn he
    exact ⟨((mem_nodes F L).mp hn).1,((mem_nodes F L).mp hn).2,he⟩
  · rintro ⟨h1,h2,he⟩
    exact mem_image.mpr ⟨⟨(j,y),(mem_nodes F L).mpr ⟨h1,h2⟩⟩,
      (SimpleGraph.mem_neighborFinset (graph F X L) u _).mpr he,rfl⟩

theorem deg_lb (h : ∀ i < L, Link k (F i) (F (i+1)) (X i))
    (start : ∀ x ∈ (F 0).cells, (F 0).back x = 0)
    (finish : ∀ x ∈ (F L).cells, d ≤ (F L).back x)
    (u : Vertex F L) : d ≤ (graph F X L).degree u := by
  obtain ⟨⟨i,x⟩,hx⟩ := u
  obtain ⟨hi,hc⟩ := (mem_nodes F L).mp hx
  let u : Vertex F L := ⟨(i,x),hx⟩
  let N := neighbors F X L u
  let A := (F i).inside x
  have self : tag i A ⊆ N := by
    rintro ⟨j,y⟩ hy
    obtain ⟨rfl,hy⟩ := tag_mem.mp hy
    exact (neighbors_mem F X L u j y).mpr ⟨hi,(mem_filter.mp hy).1,.inl ⟨rfl,(mem_filter.mp hy).2⟩⟩
  have pred : ∃ B, tag (i-1) B ⊆ N ∧ (F i).back x ≤ B.card ∧ Disjoint (tag (i-1) B) (tag i A) := by
    cases i with
    | zero =>
      refine ⟨∅, by simp [tag], ?_, by simp [tag]⟩
      rw [start x hc]; exact Nat.zero_le _
    | succ i =>
      refine ⟨(F i).incoming (X i) x,?_,((h i hi).2.2.2.1 x hc).2,separated (by omega)⟩
      rintro ⟨j,y⟩ hy
      obtain ⟨hj,hcell⟩ := tag_mem.mp hy
      change j = i at hj
      subst j
      exact (neighbors_mem F X L u i y).mpr
        ⟨by omega,(mem_filter.mp hcell).1,.inr (.inr ⟨rfl,(mem_filter.mp hcell).2⟩)⟩
  obtain ⟨B,hB,hb,hd⟩ := pred
  rw [← neighbors_card]
  change d ≤ N.card
  by_cases e : i = L
  · have hh := card_le_card hB
    rw [tag_card] at hh
    apply le_trans _ (hb.trans hh)
    subst i; exact finish x hc
  have hlt : i < L := by omega
  let C := (F (i+1)).outgoing (X i) x
  have next : tag (i+1) C ⊆ N := by
    rintro ⟨j,y⟩ hy
    obtain ⟨hj,hcell⟩ := tag_mem.mp hy
    subst j
    exact (neighbors_mem F X L u (i+1) y).mpr
      ⟨hlt,(mem_filter.mp hcell).1,.inr (.inl ⟨rfl,(mem_filter.mp hcell).2⟩)⟩
  have hh := card_le_card (union_subset (union_subset hB self) next)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨separated (by omega),separated (by omega)⟩),card_union_of_disjoint hd,
    tag_card,tag_card,tag_card] at hh
  exact ((h i hlt).2.2.1 x hc).trans ((Nat.add_le_add_right (Nat.add_le_add_right hb _) _).trans hh)


theorem realize (hL : 1 ≤ L) (h : ∀ i < L, Link k (F i) (F (i+1)) (X i))
    (start : ∀ x ∈ (F 0).cells, (F 0).back x = 0) (first : (F 0).size = 1)
    (second : (F 1).size = d) (finish : ∀ x ∈ (F L).cells, d ≤ (F L).back x) :
    (graph F X L).Connected ∧ (graph F X L).CliqueFree (k+1) ∧
    (graph F X L).minDegree = d ∧ L ≤ (graph F X L).diam := by
  obtain ⟨x,hx⟩ := card_eq_one.mp first
  let root : Vertex F L := ⟨(0,x),(mem_nodes F L).mpr ⟨by omega,by simp [hx]⟩⟩
  have uniq : ∀ y ∈ (F 0).cells, y = x := by simp [hx]
  have : Nonempty (Vertex F L) := ⟨root⟩
  have reach : ∀ i, ∀ v : Vertex F L, v.val.1 = i → (graph F X L).Reachable root v := by
    intro i
    induction i with
    | zero =>
      intro v hv
      have hc := (node_info F L v).2
      rw [hv] at hc
      have he : v = root := Subtype.ext (Prod.ext hv (uniq _ hc))
      subst v; exact SimpleGraph.Reachable.rfl
    | succ i ih =>
      intro v hv
      obtain ⟨hl,hc⟩ := node_info F L v
      rw [hv] at hl hc
      obtain ⟨y,hy⟩ := card_pos.mp (((h i hl).2.2.2.1 _ hc).1)
      let u : Vertex F L := ⟨(i,y),(mem_nodes F L).mpr ⟨by omega,(mem_filter.mp hy).1⟩⟩
      have he : (graph F X L).Adj u v := .inr (.inl ⟨hv.symm,(mem_filter.mp hy).2⟩)
      exact (ih u rfl).trans he.reachable
  have conn : (graph F X L).Connected :=
    SimpleGraph.Connected.mk fun u v => (reach _ u rfl).symm.trans (reach _ v rfl)
  refine ⟨conn,graph_clique F X L hL h,le_antisymm ?_
    (SimpleGraph.le_minDegree_of_forall_le_degree _ _ (deg_lb F X L h start finish)),?_⟩
  · apply ((graph F X L).minDegree_le_degree root).trans
    have sub : neighbors F X L root ⊆ tag 1 (F 1).cells := by
      rintro ⟨j,y⟩ hy
      obtain ⟨_,hc,he⟩ := (neighbors_mem F X L root j y).mp hy
      change edge F X (0,x) (j,y) at he
      simp only [edge] at he
      rcases he with ⟨rfl,hx'⟩|⟨rfl,_⟩|⟨hh,_⟩
      · exact (hx'.1 (uniq _ hc).symm).elim
      · exact tag_mem.mpr ⟨rfl,hc⟩
      · omega
    have bound := card_le_card sub
    rw [neighbors_card,tag_card] at bound
    exact bound.trans_eq second
  · have hlast : 0 < (F L).size := by
      have e := (h (L-1) (by omega)).2.1
      rwa [Nat.sub_add_cancel hL] at e
    obtain ⟨y,hy⟩ := card_pos.mp hlast
    let far : Vertex F L := ⟨(L,y),(mem_nodes F L).mpr ⟨le_rfl,hy⟩⟩
    have len : ∀ {u v}, ∀ q : (graph F X L).Walk u v, v.val.1 ≤ u.val.1 + q.length := by
      intro u v q
      induction q with
      | nil => simp
      | cons e q ih =>
        rw [SimpleGraph.Walk.length_cons]
        rcases e with ⟨hh,_⟩|⟨hh,_⟩|⟨hh,_⟩ <;> omega
    obtain ⟨q,hq⟩ := conn.exists_walk_length_eq_dist root far
    have hh := len q
    change L ≤ 0 + q.length at hh
    rw [zero_add,hq] at hh
    exact hh.trans (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 conn))

end E612.Odd
