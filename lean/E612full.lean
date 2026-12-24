import Mathlib

set_option linter.deprecated false
set_option linter.unusedVariables false

set_option maxRecDepth 100000

open Finset

namespace E612

/-! ## The layered graph -/

/-- Vertices: pairs (layer `i < L`, index `j < S i`). -/
abbrev Vx (L : ℕ) (S : ℕ → ℕ) := Σ i : Fin L, Fin (S i)

/-- Two vertices are adjacent when they lie in consecutive layers, or in the same layer `i`
and their indices are different modulo `g i`. -/
def LG (L : ℕ) (S g : ℕ → ℕ) : SimpleGraph (Vx L S) where
  Adj u v := (u.1.val = v.1.val ∧ u.2.val % g u.1 ≠ v.2.val % g v.1) ∨
    u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val
  symm := ⟨by
    rintro u v (⟨h1, h2⟩ | h | h)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by rintro u (⟨_, h⟩ | h | h) <;> first | exact h rfl | omega⟩

instance (L : ℕ) (S g : ℕ → ℕ) : DecidableRel (LG L S g).Adj := fun u v => by
  unfold LG; infer_instance

theorem card_Vx (L : ℕ) (S : ℕ → ℕ) : Fintype.card (Vx L S) = ∑ i ∈ range L, S i := by
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]; simp

/-- number of neighbours of `(i,j)` in layer `i'` -/
def nb (S g : ℕ → ℕ) (i j i' : ℕ) : ℕ :=
  ((range (S i')).filter (fun j' => (i = i' ∧ j % g i ≠ j' % g i') ∨ i + 1 = i' ∨ i' + 1 = i)).card

theorem degree_eq (L : ℕ) (S g : ℕ → ℕ) (u : Vx L S) :
    (LG L S g).degree u = ∑ i' ∈ range L, nb S g u.1 u.2 i' := by
  rw [← Fin.sum_univ_eq_sum_range]
  have h : (LG L S g).neighborFinset u = (univ : Finset (Fin L)).sigma (fun i' =>
      (univ : Finset (Fin (S i'))).filter (fun j' =>
        (u.1.val = i'.val ∧ u.2.val % g u.1 ≠ j'.val % g i') ∨
          u.1.val + 1 = i'.val ∨ i'.val + 1 = u.1.val)) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_sigma, mem_univ, true_and, mem_filter]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_sigma]
  refine sum_congr rfl fun i' _ => ?_
  unfold nb
  rw [card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun j' => if (u.1.val = i'.val ∧ u.2.val % g u.1 ≠ j' % g i') ∨
          u.1.val + 1 = i'.val ∨ i'.val + 1 = u.1.val then 1 else 0) (S i')

/-- a residue class modulo `g` in `{0,…,s-1}` has at most `Q` elements when `s ≤ g Q` -/
theorem class_card (s g Q c : ℕ) (hg : 0 < g) (h : s ≤ g * Q) :
    ((range s).filter (fun x => x % g = c)).card ≤ Q := by
  have := card_le_card_of_injOn (s := (range s).filter (fun x => x % g = c)) (t := range Q)
    (fun x => x / g) (by
      intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx
      simp only [coe_range, Set.mem_Iio]
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx.1 h)) (by
      intro x hx y hy hxy
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
      simp only at hxy
      rw [← Nat.div_add_mod x g, ← Nat.div_add_mod y g, hxy, hx.2, hy.2])
  simpa using this

theorem nb_same (S g Q : ℕ → ℕ) (i j : ℕ) (hg : 0 < g i) (h : S i ≤ g i * Q i) :
    S i ≤ nb S g i j i + Q i := by
  have h1 := class_card (S i) (g i) (Q i) (j % g i) hg h
  have h2 : range (S i) ⊆
      ((range (S i)).filter (fun j' => (i = i ∧ j % g i ≠ j' % g i) ∨ i + 1 = i ∨ i + 1 = i)) ∪
      ((range (S i)).filter (fun x => x % g i = j % g i)) := by
    intro x hx
    simp only [mem_union, mem_filter]
    by_cases hc : x % g i = j % g i
    · exact Or.inr ⟨hx, hc⟩
    · exact Or.inl ⟨hx, Or.inl (by simpa using fun h => hc h.symm)⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [card_range] at h3
  unfold nb
  omega

theorem nb_adj (S g : ℕ → ℕ) (i j i' : ℕ) (h : i + 1 = i' ∨ i' + 1 = i) :
    nb S g i j i' = S i' := by
  unfold nb
  rw [filter_true_of_mem (fun x _ => Or.inr h), card_range]

theorem nb_far (S g : ℕ → ℕ) (i j i' : ℕ) (h0 : i ≠ i') (h1 : i + 1 ≠ i') (h2 : i' + 1 ≠ i) :
    nb S g i j i' = 0 := by
  unfold nb
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro x _ (⟨h, _⟩ | h | h)
  · exact h0 h
  · exact h1 h
  · exact h2 h

theorem deg_lower (L : ℕ) (S g Q : ℕ → ℕ) (d : ℕ) (hL : 2 ≤ L)
    (hg : ∀ i, 0 < g i) (hQ : ∀ i, i < L → S i ≤ g i * Q i)
    (c0 : d + Q 0 ≤ S 0 + S 1)
    (cm : ∀ i, i + 2 < L → d + Q (i + 1) ≤ S i + S (i + 1) + S (i + 2))
    (cl : d + Q (L - 1) ≤ S (L - 2) + S (L - 1)) (u : Vx L S) :
    d ≤ (LG L S g).degree u := by
  rw [degree_eq]
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := u
  simp only
  have hs := nb_same S g Q i j (hg i) (hQ i hi)
  by_cases h0 : i = 0
  · subst h0
    have hsub : ({0, 1} : Finset ℕ) ⊆ range L := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
    have h := sum_le_sum_of_subset (f := nb S g 0 j) hsub
    rw [sum_pair (by omega), nb_adj S g 0 j 1 (Or.inl rfl)] at h
    omega
  · by_cases h1 : i + 1 = L
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hsub : ({i, i + 1} : Finset ℕ) ⊆ range L := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
      have h := sum_le_sum_of_subset (f := nb S g (i + 1) j) hsub
      rw [sum_pair (by omega), nb_adj S g (i + 1) j i (Or.inr rfl)] at h
      have e1 : L - 1 = i + 1 := by omega
      have e2 : L - 2 = i := by omega
      rw [e1, e2] at cl
      omega
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hsub : ({i, i + 1, i + 2} : Finset ℕ) ⊆ range L := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
      have h := sum_le_sum_of_subset (f := nb S g (i + 1) j) hsub
      rw [sum_insert (by simp), sum_pair (by omega), nb_adj S g (i + 1) j i (Or.inr rfl),
        nb_adj S g (i + 1) j (i + 2) (Or.inl rfl)] at h
      have := cm i (by omega)
      omega

theorem deg_first (L : ℕ) (S g : ℕ → ℕ) (s : ℕ) (hL : 2 ≤ L) (hg : g 0 = 2) (hS : S 0 = 2 * s)
    (h0 : 0 < L) (h1 : 0 < S 0) :
    (LG L S g).degree ⟨⟨0, h0⟩, ⟨0, h1⟩⟩ ≤ s + S 1 := by
  rw [degree_eq]
  simp only
  have hsub : ({0, 1} : Finset ℕ) ⊆ range L := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
  rw [← sum_subset hsub (fun x _ hx => by
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact nb_far S g 0 0 x (by omega) (by omega) (by omega)), sum_pair (by omega),
    nb_adj S g 0 0 1 (Or.inl rfl)]
  have : nb S g 0 0 0 ≤ s := by
    unfold nb
    refine (card_le_card (t := (range (S 0)).filter (fun x => x % 2 = 1)) ?_).trans
      (class_card (S 0) 2 s 1 (by norm_num) hS.le)
    intro x hx
    simp only [mem_filter, hg] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rcases hx.2 with ⟨_, h⟩ | h | h <;> omega
  omega

theorem cliqueFree (L : ℕ) (S g : ℕ → ℕ) (k : ℕ) (hg : ∀ i, 0 < g i)
    (hk : ∀ i, i < L → g i + g (i + 1) ≤ k) : (LG L S g).CliqueFree (k + 1) := by
  intro t ht
  have hne : t.Nonempty := by rw [← card_pos, ht.card_eq]; omega
  obtain ⟨u, hu, hmin⟩ := exists_min_image t (fun v => v.1.val) hne
  have hlay : ∀ v ∈ t, v.1.val = u.1.val ∨ v.1.val = u.1.val + 1 := by
    intro v hv
    by_cases huv : u = v
    · left; rw [huv]
    · have hm := hmin v hv
      rcases ht.isClique (mem_coe.2 hu) (mem_coe.2 hv) huv with ⟨h, _⟩ | h | h <;> omega
  have hc := card_le_card_of_injOn (s := t) (t := range (g u.1 + g (u.1 + 1)))
    (fun v => if v.1.val = u.1.val then v.2.val % g u.1 else g u.1 + v.2.val % g (u.1 + 1))
    (by
      intro v _
      simp only [coe_range, Set.mem_Iio]
      have h1 := Nat.mod_lt v.2.val (hg u.1)
      have h2 := Nat.mod_lt v.2.val (hg (u.1 + 1))
      split_ifs <;> omega)
    (by
      intro v hv w hw hvw
      by_contra hne
      have hadj := ht.isClique hv hw hne
      have h1 := Nat.mod_lt v.2.val (hg u.1)
      have h2 := Nat.mod_lt w.2.val (hg u.1)
      have h3 := hlay v (mem_coe.1 hv)
      have h4 := hlay w (mem_coe.1 hw)
      simp only at hvw
      by_cases hv0 : v.1.val = u.1.val
      · by_cases hw0 : w.1.val = u.1.val
        · rw [if_pos hv0, if_pos hw0] at hvw
          rcases hadj with ⟨_, h⟩ | h | h
          · rw [congrArg g hv0, congrArg g hw0] at h; exact h hvw
          · omega
          · omega
        · rw [if_pos hv0, if_neg hw0] at hvw; omega
      · by_cases hw0 : w.1.val = u.1.val
        · rw [if_neg hv0, if_pos hw0] at hvw; omega
        · rw [if_neg hv0, if_neg hw0] at hvw
          have hv1 : v.1.val = u.1.val + 1 := by omega
          have hw1 : w.1.val = u.1.val + 1 := by omega
          rcases hadj with ⟨_, h⟩ | h | h
          · rw [congrArg g hv1, congrArg g hw1] at h; exact h (by omega)
          · omega
          · omega)
  rw [ht.card_eq, card_range] at hc
  have := hk u.1.val u.1.isLt
  omega

theorem connected (L : ℕ) (S g : ℕ → ℕ) (hL : 2 ≤ L) (hS : ∀ i, i < L → 0 < S i) :
    (LG L S g).Connected := by
  let root : Vx L S := ⟨⟨0, by omega⟩, ⟨0, hS 0 (by omega)⟩⟩
  have key : ∀ n, ∀ u : Vx L S, u.1.val = n → (LG L S g).Reachable root u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      let w : Vx L S := ⟨⟨1, by omega⟩, ⟨0, hS 1 (by omega)⟩⟩
      have a1 : (LG L S g).Adj root w := Or.inr (Or.inl rfl)
      have a2 : (LG L S g).Adj w u := Or.inr (Or.inr (by rw [hu]))
      exact a1.reachable.trans a2.reachable
    | succ n ih =>
      intro u hu
      have hn : n < L := by have := u.1.isLt; omega
      let w : Vx L S := ⟨⟨n, hn⟩, ⟨0, hS n hn⟩⟩
      have a2 : (LG L S g).Adj w u := Or.inr (Or.inl (by rw [hu]))
      exact (ih w rfl).trans a2.reachable
  have : Nonempty (Vx L S) := ⟨root⟩
  exact SimpleGraph.Connected.mk fun u v => (key _ u rfl).symm.trans (key _ v rfl)

theorem walk_len (L : ℕ) (S g : ℕ → ℕ) {u v : Vx L S} (p : (LG L S g).Walk u v) :
    v.1.val ≤ u.1.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases h with ⟨h, _⟩ | h | h <;> omega

theorem diam_lower (L : ℕ) (S g : ℕ → ℕ) (hL : 2 ≤ L) (hS : ∀ i, i < L → 0 < S i) :
    L - 1 ≤ (LG L S g).diam := by
  have hc := connected L S g hL hS
  let u : Vx L S := ⟨⟨0, by omega⟩, ⟨0, hS 0 (by omega)⟩⟩
  let v : Vx L S := ⟨⟨L - 1, by omega⟩, ⟨0, hS (L - 1) (by omega)⟩⟩
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  have h1 := walk_len L S g p
  have : Nonempty (Vx L S) := ⟨u⟩
  have h2 := SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hc) (u := u) (v := v)
  have e1 : u.1.val = 0 := rfl
  have e2 : v.1.val = L - 1 := rfl
  omega

/-! ## Periodic blocks -/

/-- `A` (layer sizes), `G` (numbers of classes), `Q` (bounds for class sizes) are `p`-periodic
and satisfy the local conditions for degree `d`, with at most `k` classes in two
consecutive layers. -/
structure Good (k p d : ℕ) (A G Q : ℕ → ℕ) : Prop where
  posG : ∀ i, 0 < G i
  posA : ∀ i, 0 < A i
  cls : ∀ i, A i ≤ G i * Q i
  qle : ∀ i, Q i ≤ A i
  clq : ∀ i, G i + G (i + 1) ≤ k
  deg : ∀ i, d + Q (i + 1) ≤ A i + A (i + 1) + A (i + 2)
  a0 : A 0 < d
  a1 : Q 0 + A 0 ≤ d + A 1
  g0 : 2 + G 0 ≤ k
  g1 : ∀ m, G (m * p + (p - 1)) + 2 ≤ k

/-- sizes of the capped sequence `cap, m blocks, cap` -/
def capS (d n : ℕ) (A : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 2 * (d - A 0) else if i ≤ n then A (i - 1) else 2 * d
def capG (n : ℕ) (G : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i ≤ n then G (i - 1) else if i = n + 1 then 2 else 1
def capQ (d n : ℕ) (A Q : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then d - A 0 else if i ≤ n then Q (i - 1) else d

theorem capped (k p d : ℕ) (A G Q : ℕ → ℕ) (h : Good k p d A G Q) (hp : 2 ≤ p) (m : ℕ)
    (hm : 1 ≤ m) : ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.CliqueFree (k + 1) ∧ H.minDegree = d ∧ m * p + 1 ≤ H.diam ∧
      Fintype.card V ≤ (∑ i ∈ range (m * p), A i) + 4 * d := by
  have hn : 2 ≤ m * p := le_trans hp (Nat.le_mul_of_pos_left p hm)
  have hlast : G (m * p - 1) + 2 ≤ k := by
    have := h.g1 (m - 1)
    have e : (m - 1) * p + (p - 1) = m * p - 1 := by
      obtain ⟨m, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul]; omega
    rwa [e] at this
  generalize hN : m * p = n at *
  have hk := h.g0
  have hG0 := h.posG 0
  have ha0 := h.a0
  have ha1 := h.a1
  have hSpos : ∀ i, i < n + 2 → 0 < capS d n A i := by
    intro i _
    unfold capS
    split_ifs
    · omega
    · exact h.posA _
    · omega
  have hGpos : ∀ i, 0 < capG n G i := by
    intro i
    unfold capG
    split_ifs
    · omega
    · exact h.posG _
    · omega
    · omega
  have hcls : ∀ i, i < n + 2 → capS d n A i ≤ capG n G i * capQ d n A Q i := by
    intro i hi
    unfold capS capG capQ
    split_ifs
    · omega
    · exact h.cls _
    · omega
    · omega
  have hclq : ∀ i, i < n + 2 → capG n G i + capG n G (i + 1) ≤ k := by
    intro i hi
    unfold capG
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]; exact h.g0
    · by_cases h1 : i + 1 ≤ n
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos h1]
        have := h.clq (i - 1)
        rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this
      · by_cases h2 : i = n
        · subst h2
          rw [if_neg (by omega), if_pos le_rfl, if_neg (by omega), if_neg h1, if_pos rfl]
          exact hlast
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
          omega
  have hlow : ∀ u, d ≤ (LG (n + 2) (capS d n A) (capG n G)).degree u := by
    refine deg_lower (n + 2) _ _ (capQ d n A Q) d (by omega) hGpos hcls ?_ ?_ ?_
    · have e : capS d n A 1 = A 0 := by
        unfold capS; rw [if_neg (by omega), if_pos (by omega)]
      have e0 : capS d n A 0 = 2 * (d - A 0) := by simp [capS]
      have e1 : capQ d n A Q 0 = d - A 0 := by simp [capQ]
      rw [e, e0, e1]
      omega
    · intro i hi
      simp only [capS, capQ]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [if_neg (by omega), if_pos (by omega), if_pos rfl, if_neg (by omega),
          if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        have e1 : 0 + 1 - 1 = 0 := rfl
        have e2 : 0 + 2 - 1 = 1 := rfl
        rw [e1, e2]; omega
      · have hd := h.deg (i - 1)
        rw [show i - 1 + 1 = i + 1 - 1 by omega, show i - 1 + 2 = i + 2 - 1 by omega] at hd
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
          if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        by_cases h2 : i + 2 ≤ n
        · rw [if_pos h2]; exact hd
        · rw [if_neg h2]
          -- the layer before the last cap
          have hq : Q (i + 1 - 1) ≤ A (i + 1 - 1) + d := by
            have := h.qle (i + 1 - 1)
            omega
          omega
    · simp only [capS, capQ]
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos le_rfl,
        if_neg (by omega), if_neg (by omega)]
      omega
  have : Nonempty (Vx (n + 2) (capS d n A)) := ⟨⟨⟨0, by omega⟩, ⟨0, hSpos 0 (by omega)⟩⟩⟩
  refine ⟨Vx (n + 2) (capS d n A), inferInstance, LG (n + 2) (capS d n A) (capG n G),
    inferInstance, connected _ _ _ (by omega) hSpos, cliqueFree _ _ _ k hGpos hclq, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree _ _ hlow)
    refine (SimpleGraph.minDegree_le_degree _ ⟨⟨0, by omega⟩, ⟨0, hSpos 0 (by omega)⟩⟩).trans ?_
    refine (deg_first (n + 2) (capS d n A) (capG n G) (d - A 0) (by omega) (by simp [capG])
      (by simp [capS]) (by omega) (hSpos 0 (by omega))).trans ?_
    simp only [capS]
    rw [if_neg (by omega), if_pos (by omega), Nat.sub_self]
    omega
  · have := diam_lower (n + 2) (capS d n A) (capG n G) (by omega) hSpos
    omega
  · rw [card_Vx, sum_range_succ, sum_range_succ']
    have e0 : capS d n A 0 = 2 * (d - A 0) := by simp [capS]
    have e1 : capS d n A (n + 1) = 2 * d := by simp [capS]
    have e2 : ∑ i ∈ range n, capS d n A (i + 1) = ∑ i ∈ range n, A i := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [capS]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
    rw [e0, e1, e2]
    omega

/-! ## The conjecture -/

/-- Part (i) of the conjecture of Erdős, Pach, Pollack and Tuza for the fixed values `r`, `d`
(`K_{2r}`-free graphs of minimum degree `d`), with an additive constant that may depend on both. -/
def EvenConjAt (r d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
    H.Connected → H.CliqueFree (2 * r) → H.minDegree = d →
      (H.diam : ℝ) ≤ 2 * (r - 1) * (3 * r + 2) / (2 * r ^ 2 - 1) * (Fintype.card V / d) + C

theorem sum_blocks (A : ℕ → ℕ) (p : ℕ) (hA : ∀ i, A (i + p) = A i) (m : ℕ) :
    ∑ i ∈ range (m * p), A i = m * ∑ i ∈ range p, A i := by
  have hA' : ∀ m i, A (m * p + i) = A i := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [← ih i, ← hA (m * p + i)]; congr 1; ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    congr 1
    exact sum_congr rfl fun i _ => hA' m i

theorem refute_core (r p t : ℕ) (A : ℕ → ℕ) (hr : 2 ≤ r) (ht : 0 < t)
    (hgr : ∀ m, 1 ≤ m → ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.CliqueFree (2 * r - 1 + 1) ∧ H.minDegree = t * ((r - 1) * (3 * r + 2)) ∧
      m * p + 1 ≤ H.diam ∧
      Fintype.card V ≤ (∑ i ∈ range (m * p), A i) + 4 * (t * ((r - 1) * (3 * r + 2))))
    (hper : ∀ i, A (i + p) = A i)
    (hsum : 2 * (∑ i ∈ range p, A i) + 1 ≤ (2 * r ^ 2 - 1) * p * t) :
    ¬ EvenConjAt r (t * ((r - 1) * (3 * r + 2))) := by
  rintro ⟨C, hC⟩
  set d := t * ((r - 1) * (3 * r + 2)) with hd
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * r ^ 2 - 1 := ⟨_, rfl⟩
  have hr2 : 1 ≤ 2 * r ^ 2 := by nlinarith
  have hMr : (M : ℝ) = 2 * (r : ℝ) ^ 2 - 1 := by rw [hM, Nat.cast_sub hr2]; push_cast; ring
  have hMpos : (0 : ℝ) < M := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rw [hMr]; nlinarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hdr : (d : ℝ) = t * ((r - 1) * (3 * r + 2)) := by
    rw [hd]; push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; ring
  have hd0 : (0 : ℝ) < ((r : ℝ) - 1) * (3 * r + 2) := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    apply mul_pos <;> linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * (d : ℝ) + |C| * (M * t))
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exfalso
      have : (0 : ℝ) ≤ 8 * (d : ℝ) + |C| * (M * t) := by positivity
      simp at hm; linarith
    · exact h0
  obtain ⟨V, iV, H, iH, hcon, hcl, hmin, hdiam, hcard⟩ := hgr m hm1
  have hcl' : H.CliqueFree (2 * r) := by
    have e : 2 * r - 1 + 1 = 2 * r := by omega
    rwa [e] at hcl
  have hb := hC V H hcon hcl' hmin
  rw [sum_blocks A p hper m] at hcard
  have hcard' : (Fintype.card V : ℝ) ≤ m * (∑ i ∈ range p, A i : ℕ) + 4 * d := by
    exact_mod_cast hcard
  have hsum' : 2 * ((∑ i ∈ range p, A i : ℕ) : ℝ) + 1 ≤ M * p * t := by
    rw [hM]; exact_mod_cast hsum
  have hdiam' : (m : ℝ) * p + 1 ≤ H.diam := by exact_mod_cast hdiam
  have e1 : 2 * ((r : ℝ) - 1) * (3 * r + 2) / (2 * r ^ 2 - 1) * (Fintype.card V / d)
      = 2 * Fintype.card V / (M * t) := by
    have hr1 : (r : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      exact ne_of_gt (by linarith)
    rw [← hMr, hdr]
    field_simp
  rw [e1] at hb
  have hMt : (0 : ℝ) < M * t := mul_pos hMpos htpos
  have h5 : (m : ℝ) * p + 1 ≤ 2 * Fintype.card V / (M * t) + C := hdiam'.trans hb
  have h6 : ((m : ℝ) * p + 1) * (M * t) ≤ 2 * Fintype.card V + C * (M * t) := by
    have := mul_le_mul_of_nonneg_right h5 hMt.le
    rwa [add_mul (2 * (Fintype.card V : ℝ) / (M * t)), div_mul_cancel₀ _ hMt.ne'] at this
  have h7 : C * (M * t) ≤ |C| * (M * t) := mul_le_mul_of_nonneg_right (le_abs_self C) hMt.le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h8 := mul_le_mul_of_nonneg_left hsum' hm0
  nlinarith

theorem refute (r p t : ℕ) (hr : 2 ≤ r) (ht : 0 < t) (hp : 2 ≤ p) (A G Q : ℕ → ℕ)
    (hper : ∀ i, A (i + p) = A i)
    (h : Good (2 * r - 1) p (t * ((r - 1) * (3 * r + 2))) A G Q)
    (hsum : 2 * (∑ i ∈ range p, A i) + 1 ≤ (2 * r ^ 2 - 1) * p * t) :
    ¬ EvenConjAt r (t * ((r - 1) * (3 * r + 2))) :=
  refute_core r p t A hr ht (fun m hm => capped _ p _ A G Q h hp m hm) hper hsum

/-! ## Certificates -/

/-- the `p`-periodic sequence given by a list -/
def per (p : ℕ) (l : List ℕ) (i : ℕ) : ℕ := l.getD (i % p) 0

theorem per_add (p : ℕ) (l : List ℕ) (i j : ℕ) : per p l (i % p + j) = per p l (i + j) := by
  unfold per; rw [Nat.mod_add_mod]

/-- finite check for one row of a table -/
def Row (k p d : ℕ) (G A Q : List ℕ) : Prop :=
  (∀ i < p, 0 < per p G i ∧ 0 < per p A i ∧ per p A i ≤ per p G i * per p Q i ∧
    per p Q i ≤ per p A i ∧
    per p G i + per p G (i + 1) ≤ k ∧
    d + per p Q (i + 1) ≤ per p A i + per p A (i + 1) + per p A (i + 2)) ∧
  per p A 0 < d ∧ per p Q 0 + per p A 0 ≤ d + per p A 1 ∧ 2 + per p G 0 ≤ k ∧
  per p G (p - 1) + 2 ≤ k

instance (k p d : ℕ) (G A Q : List ℕ) : Decidable (Row k p d G A Q) := by
  unfold Row; infer_instance

/-- rows are additive: `c` times a row for degree `d₁` plus a row for degree `d₂` -/
theorem Row.good {k p d₁ d₂ : ℕ} {G A₁ Q₁ A₂ Q₂ : List ℕ} (hp : 2 ≤ p) (c : ℕ)
    (h1 : Row k p d₁ G A₁ Q₁) (h2 : Row k p d₂ G A₂ Q₂) :
    Good k p (c * d₁ + d₂) (fun i => c * per p A₁ i + per p A₂ i) (per p G)
      (fun i => c * per p Q₁ i + per p Q₂ i) := by
  have hp0 : 0 < p := by omega
  have ext : ∀ {d : ℕ} {A Q : List ℕ}, Row k p d G A Q → ∀ i, 0 < per p G i ∧ 0 < per p A i ∧
      per p A i ≤ per p G i * per p Q i ∧ per p Q i ≤ per p A i ∧
      per p G i + per p G (i + 1) ≤ k ∧
      d + per p Q (i + 1) ≤ per p A i + per p A (i + 1) + per p A (i + 2) := by
    intro d A Q h i
    have := h.1 (i % p) (Nat.mod_lt i hp0)
    have e : ∀ l, per p l (i % p) = per p l i := fun l => per_add p l i 0
    simpa only [per_add, e] using this
  have e1 := ext h1
  have e2 := ext h2
  obtain ⟨-, a1, b1, -, -⟩ := h1
  obtain ⟨-, a2, b2, g2, l2⟩ := h2
  refine ⟨fun i => (e2 i).1, fun i => Nat.add_pos_right _ (e2 i).2.1, fun i => ?_, fun i => ?_,
    fun i => (e2 i).2.2.2.2.1, fun i => ?_, ?_, ?_, g2, fun m => ?_⟩
  · have x := Nat.mul_le_mul_left c (e1 i).2.2.1
    have y := (e2 i).2.2.1
    calc c * per p A₁ i + per p A₂ i ≤ c * (per p G i * per p Q₁ i) + per p G i * per p Q₂ i :=
          Nat.add_le_add x y
      _ = _ := by ring
  · exact Nat.add_le_add (Nat.mul_le_mul_left c (e1 i).2.2.2.1) (e2 i).2.2.2.1
  · have x := Nat.mul_le_mul_left c (e1 i).2.2.2.2.2
    have y := (e2 i).2.2.2.2.2
    simp only [Nat.mul_add] at x
    omega
  · have x := Nat.mul_le_mul_left c a1.le
    omega
  · have x := Nat.mul_le_mul_left c b1
    simp only [Nat.mul_add] at x
    omega
  · have : per p G (m * p + (p - 1)) = per p G (p - 1) := by
      unfold per; rw [Nat.mul_comm m p, Nat.mul_add_mod]
    rw [this]; exact l2

theorem finish (r p t₁ t₂ : ℕ) (hr : 2 ≤ r) (ht : 0 < t₂) (hp : 2 ≤ p) {G A₁ Q₁ A₂ Q₂ : List ℕ}
    (h1 : Row (2 * r - 1) p (t₁ * ((r - 1) * (3 * r + 2))) G A₁ Q₁)
    (h2 : Row (2 * r - 1) p (t₂ * ((r - 1) * (3 * r + 2))) G A₂ Q₂)
    (s1 : 2 * (∑ i ∈ range p, per p A₁ i) ≤ (2 * r ^ 2 - 1) * p * t₁)
    (s2 : 2 * (∑ i ∈ range p, per p A₂ i) + 1 ≤ (2 * r ^ 2 - 1) * p * t₂) (c : ℕ) :
    ¬ EvenConjAt r ((c * t₁ + t₂) * ((r - 1) * (3 * r + 2))) := by
  have hg := Row.good hp c h1 h2
  have e : c * (t₁ * ((r - 1) * (3 * r + 2))) + t₂ * ((r - 1) * (3 * r + 2))
      = (c * t₁ + t₂) * ((r - 1) * (3 * r + 2)) := by ring
  rw [e] at hg
  refine refute r p (c * t₁ + t₂) hr (by omega) hp _ _ _ (fun i => ?_) hg ?_
  · simp only [per, Nat.add_mod_right]
  · rw [sum_add_distrib, ← mul_sum]
    have x := Nat.mul_le_mul_left c s1
    have e2 : (2 * r ^ 2 - 1) * p * (c * t₁ + t₂)
        = c * ((2 * r ^ 2 - 1) * p * t₁) + (2 * r ^ 2 - 1) * p * t₂ := by ring
    rw [e2]
    have e3 : c * (2 * ∑ i ∈ range p, per p A₁ i) = 2 * (c * ∑ i ∈ range p, per p A₁ i) := by ring
    omega

/-! ## Blocks in which layers may share colours -/

abbrev Wx (L k : ℕ) (a : ℕ → ℕ → ℕ) := Σ i : Fin L, Σ c : Fin k, Fin (a i c)

/-- layers `0..L-1`, colours `0..k-1`, `a i c` vertices of colour `c` in layer `i`; vertices are
adjacent when their layers differ by at most one and their colours differ -/
def CG (L k : ℕ) (a : ℕ → ℕ → ℕ) : SimpleGraph (Wx L k a) where
  Adj u v := (u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1) ∧ u.2.1.val ≠ v.2.1.val
  symm := ⟨fun _ _ h => ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (L k : ℕ) (a : ℕ → ℕ → ℕ) : DecidableRel (CG L k a).Adj := fun u v => by
  unfold CG; infer_instance

/-- size of layer `i` -/
def lsz (k : ℕ) (a : ℕ → ℕ → ℕ) (i : ℕ) : ℕ := ∑ c ∈ range k, a i c

theorem card_Wx (L k : ℕ) (a : ℕ → ℕ → ℕ) :
    Fintype.card (Wx L k a) = ∑ i ∈ range L, lsz k a i := by
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.card_sigma, lsz, ← Fin.sum_univ_eq_sum_range]; simp

/-- neighbours of a vertex of layer `i`, colour `c` in layer `i'` -/
def cnb (k : ℕ) (a : ℕ → ℕ → ℕ) (i c i' : ℕ) : ℕ :=
  ∑ c' ∈ range k, if (i ≤ i' + 1 ∧ i' ≤ i + 1) ∧ c ≠ c' then a i' c' else 0

theorem cdegree (L k : ℕ) (a : ℕ → ℕ → ℕ) (u : Wx L k a) :
    (CG L k a).degree u = ∑ i' ∈ range L, cnb k a u.1 u.2.1 i' := by
  rw [← Fin.sum_univ_eq_sum_range]
  have h : (CG L k a).neighborFinset u = (univ : Finset (Fin L)).sigma (fun i' =>
      (univ : Finset (Fin k)).sigma (fun c' => (univ : Finset (Fin (a i' c'))).filter (fun _ =>
        (u.1.val ≤ i'.val + 1 ∧ i'.val ≤ u.1.val + 1) ∧ u.2.1.val ≠ c'.val))) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_sigma, mem_univ, true_and, mem_filter]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_sigma]
  refine sum_congr rfl fun i' _ => ?_
  rw [card_sigma, cnb, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun c' _ => ?_
  split_ifs with hc
  · rw [filter_true_of_mem (fun _ _ => hc)]; simp
  · rw [filter_false_of_mem (fun _ _ => hc)]; simp

theorem cnb_near (k : ℕ) (a : ℕ → ℕ → ℕ) (i c i' : ℕ) (hc : c < k)
    (h : i ≤ i' + 1 ∧ i' ≤ i + 1) : cnb k a i c i' + a i' c = lsz k a i' := by
  unfold cnb lsz
  rw [← sum_erase_add (range k) (fun x => a i' x) (mem_range.2 hc),
    ← sum_erase_add (range k) (fun c' => if (i ≤ i' + 1 ∧ i' ≤ i + 1) ∧ c ≠ c' then a i' c' else 0)
      (mem_range.2 hc)]
  rw [if_neg (by simp), Nat.add_zero]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [if_pos ⟨h, (ne_of_mem_erase hx).symm⟩]

theorem cnb_far (k : ℕ) (a : ℕ → ℕ → ℕ) (i c i' : ℕ) (h : ¬ (i ≤ i' + 1 ∧ i' ≤ i + 1)) :
    cnb k a i c i' = 0 := by
  unfold cnb
  exact sum_eq_zero fun x _ => if_neg (fun hx => h hx.1)

theorem ccliqueFree (L k : ℕ) (a : ℕ → ℕ → ℕ) : (CG L k a).CliqueFree (k + 1) := by
  intro t ht
  have hc := card_le_card_of_injOn (s := t) (t := range k) (fun v => v.2.1.val)
    (by intro v _; simp only [coe_range, Set.mem_Iio]; exact v.2.1.isLt)
    (by
      intro v hv w hw hvw
      by_contra hne
      exact (ht.isClique hv hw hne).2 hvw)
  rw [ht.card_eq, card_range] at hc
  omega

theorem cconnected (L k : ℕ) (a : ℕ → ℕ → ℕ) (hL : 2 ≤ L) (hk : 2 ≤ k)
    (h0 : 0 < a 0 0) (h1 : 0 < a 0 1) (h2 : ∃ c < k, c ≠ 0 ∧ c ≠ 1 ∧ 0 < a 1 c)
    (h : ∀ i, i + 1 < L → ∀ c < k, 0 < a (i + 1) c → ∃ c' < k, c' ≠ c ∧ 0 < a i c')
    (h3 : ∀ c < k, 0 < a 0 c → c = 0 ∨ c = 1) :
    (CG L k a).Connected := by
  let root : Wx L k a := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, h0⟩⟩
  obtain ⟨c2, hc2, hc20, hc21, hpos⟩ := h2
  let w : Wx L k a := ⟨⟨1, by omega⟩, ⟨c2, hc2⟩, ⟨0, hpos⟩⟩
  have hrw : (CG L k a).Adj root w := ⟨⟨by simp [root, w], by simp [root, w]⟩, by
    simpa [root, w] using hc20.symm⟩
  have key : ∀ n, ∀ u : Wx L k a, u.1.val = n → (CG L k a).Reachable root u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hpu : 0 < a 0 u.2.1.val := by
        have h5 := u.2.2.isLt
        have e : a u.1.val u.2.1.val = a 0 u.2.1.val := congrFun (congrArg a hu) _
        omega
      have hcu := h3 u.2.1 u.2.1.isLt hpu
      have a2 : (CG L k a).Adj w u := ⟨⟨by simp [w, hu], by simp [w, hu]⟩, by
        show c2 ≠ u.2.1.val
        rcases hcu with h | h <;> rw [h] <;> assumption⟩
      exact hrw.reachable.trans a2.reachable
    | succ n ih =>
      intro u hu
      have hn : n + 1 < L := by have := u.1.isLt; omega
      have hpu : 0 < a (n + 1) u.2.1.val := by
        have h5 := u.2.2.isLt
        have e : a u.1.val u.2.1.val = a (n + 1) u.2.1.val := congrFun (congrArg a hu) _
        omega
      obtain ⟨c', hc', hne, hpos'⟩ := h n hn u.2.1 u.2.1.isLt hpu
      let z : Wx L k a := ⟨⟨n, by omega⟩, ⟨c', hc'⟩, ⟨0, hpos'⟩⟩
      have a2 : (CG L k a).Adj z u := ⟨⟨by show n ≤ _; omega, by show _ ≤ n + 1; omega⟩, hne⟩
      exact (ih z rfl).trans a2.reachable
  have : Nonempty (Wx L k a) := ⟨root⟩
  exact SimpleGraph.Connected.mk fun u v => (key _ u rfl).symm.trans (key _ v rfl)

theorem cwalk_len (L k : ℕ) (a : ℕ → ℕ → ℕ) {u v : Wx L k a} (p : (CG L k a).Walk u v) :
    v.1.val ≤ u.1.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := h.1.2
    omega

/-- entry of a table of class sizes, `p`-periodic in the layer -/
def ent (p : ℕ) (T : List (List ℕ)) (i c : ℕ) : ℕ := (T.getD (i % p) []).getD c 0

/-- finite check for a coloured block -/
def CRow (k p d i0 c0 : ℕ) (T : List (List ℕ)) : Prop :=
  (∀ i < p, ∀ c < k, 0 < ent p T (i + 1) c →
    d + (ent p T i c + ent p T (i + 1) c + ent p T (i + 2) c)
      ≤ lsz k (ent p T) i + lsz k (ent p T) (i + 1) + lsz k (ent p T) (i + 2)) ∧
  (∀ i < p, ∀ c < k, 0 < ent p T (i + 1) c → ∃ c' < k, c' ≠ c ∧ 0 < ent p T i c') ∧
  (∃ c < k, c ≠ 0 ∧ c ≠ 1 ∧ 0 < ent p T 0 c) ∧
  (∃ c < k, c ≠ 0 ∧ 0 < ent p T (p - 1) c) ∧ (∃ c < k, c ≠ 1 ∧ 0 < ent p T (p - 1) c) ∧
  i0 + 2 < p ∧ c0 < k ∧ 0 < ent p T (i0 + 1) c0 ∧
  lsz k (ent p T) i0 + lsz k (ent p T) (i0 + 1) + lsz k (ent p T) (i0 + 2)
    ≤ d + (ent p T i0 c0 + ent p T (i0 + 1) c0 + ent p T (i0 + 2) c0)

instance (k p d i0 c0 : ℕ) (T : List (List ℕ)) : Decidable (CRow k p d i0 c0 T) := by
  unfold CRow; infer_instance

/-- the capped sequence -/
def ccap (d n : ℕ) (e : ℕ → ℕ → ℕ) (i c : ℕ) : ℕ :=
  if i = 0 ∨ n < i then (if c < 2 then d else 0) else e (i - 1) c

theorem ccapped {k p d i0 c0 : ℕ} {T : List (List ℕ)} (h : CRow k p d i0 c0 T) (hk : 2 ≤ k)
    (hd : 0 < d) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.CliqueFree (k + 1) ∧ H.minDegree = d ∧ m * p + 1 ≤ H.diam ∧
      Fintype.card V ≤ (∑ i ∈ range (m * p), lsz k (ent p T) i) + 4 * d := by
  obtain ⟨hdeg, hcon, hc2, hl0, hl1, hi0, hc0, hpos0, heq0⟩ := h
  have hp : 0 < p := by omega
  have hper : ∀ i c, ent p T (i % p) c = ent p T i c := by
    intro i c; unfold ent; rw [Nat.mod_mod]
  have hper1 : ∀ i j c, ent p T (i % p + j) c = ent p T (i + j) c := by
    intro i j c; unfold ent; rw [Nat.mod_add_mod]
  have hls : ∀ i j, lsz k (ent p T) (i % p + j) = lsz k (ent p T) (i + j) := by
    intro i j; unfold lsz; exact sum_congr rfl fun c _ => hper1 i j c
  have hdeg' : ∀ i, ∀ c < k, 0 < ent p T (i + 1) c →
      d + (ent p T i c + ent p T (i + 1) c + ent p T (i + 2) c)
      ≤ lsz k (ent p T) i + lsz k (ent p T) (i + 1) + lsz k (ent p T) (i + 2) := by
    intro i c hc h
    have := hdeg (i % p) (Nat.mod_lt i hp) c hc (by rw [hper1]; exact h)
    have e0 := hls i 0
    rw [Nat.add_zero, Nat.add_zero] at e0
    rwa [hper, hper1, hper1, e0, hls, hls] at this
  have hcon' : ∀ i, ∀ c < k, 0 < ent p T (i + 1) c → ∃ c' < k, c' ≠ c ∧ 0 < ent p T i c' := by
    intro i c hc h
    obtain ⟨c', h1, h2, h3⟩ := hcon (i % p) (Nat.mod_lt i hp) c hc (by rw [hper1]; exact h)
    exact ⟨c', h1, h2, by rwa [hper] at h3⟩
  have hn : p ≤ m * p := Nat.le_mul_of_pos_left p hm
  have hlast : ∀ c, ent p T (m * p - 1) c = ent p T (p - 1) c := by
    intro c
    obtain ⟨m', rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
    unfold ent
    congr 2
    rw [show (m' + 1) * p - 1 = p - 1 + m' * p by rw [Nat.add_mul]; omega,
      Nat.add_mul_mod_self_right]
  generalize hN : m * p = n at *
  set A := ccap d n (ent p T) with hA
  have Amid : ∀ i c, i < n → A (i + 1) c = ent p T i c := by
    intro i c hi
    rw [hA, ccap, if_neg (by omega), Nat.add_sub_cancel]
  have Acap : ∀ i c, i = 0 ∨ n < i → A i c = if c < 2 then d else 0 := by
    intro i c hi; rw [hA, ccap, if_pos hi]
  have Smid : ∀ i, i < n → lsz k A (i + 1) = lsz k (ent p T) i := by
    intro i hi; unfold lsz; exact sum_congr rfl fun c _ => Amid i c hi
  have Scap : ∀ i, i = 0 ∨ n < i → lsz k A i = 2 * d := by
    intro i hi
    unfold lsz
    rw [sum_congr rfl fun c _ => Acap i c hi, ← sum_filter]
    have : (range k).filter (fun c => c < 2) = range 2 := by
      ext x; simp only [mem_filter, mem_range]; omega
    rw [this]; simp
  have hcapdeg : ∀ i c, i = 0 ∨ n < i → d + A i c ≤ lsz k A i := by
    intro i c hi
    rw [Scap i hi, Acap i c hi]; split_ifs <;> omega
  have hlow : ∀ u, d ≤ (CG (n + 2) k A).degree u := by
    intro u
    rw [cdegree]
    obtain ⟨⟨i, hi⟩, ⟨c, hc⟩, ⟨j, hj⟩⟩ := u
    simp only at hj ⊢
    have one : ∀ i', i' < n + 2 → (i ≤ i' + 1 ∧ i' ≤ i + 1) → (i' = 0 ∨ n < i') →
        d ≤ ∑ x ∈ range (n + 2), cnb k A i c x := by
      intro i' h1 h2 h3
      have h4 := single_le_sum (f := cnb k A i c) (fun _ _ => Nat.zero_le _) (mem_range.2 h1)
      have h5 := cnb_near k A i c i' hc h2
      have h6 := hcapdeg i' c h3
      omega
    by_cases h0 : i = 0
    · exact one i hi (by omega) (Or.inl h0)
    by_cases h1 : n < i
    · exact one i hi (by omega) (Or.inr h1)
    by_cases h2 : i = 1
    · exact one 0 (by omega) (by omega) (Or.inl rfl)
    by_cases h3 : i = n
    · exact one (n + 1) (by omega) (by omega) (Or.inr (by omega))
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 2 := ⟨i - 2, by omega⟩
    have hsub : ({l + 1, l + 2, l + 3} : Finset ℕ) ⊆ range (n + 2) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
    have h := sum_le_sum_of_subset (f := cnb k A (l + 2) c) hsub
    rw [sum_insert (by simp), sum_pair (by omega)] at h
    have g1 := cnb_near k A (l + 2) c (l + 1) hc (by omega)
    have g2 := cnb_near k A (l + 2) c (l + 2) hc (by omega)
    have g3 := cnb_near k A (l + 2) c (l + 3) hc (by omega)
    rw [Amid l c (by omega), Smid l (by omega)] at g1
    rw [show l + 2 = l + 1 + 1 by ring, Amid (l + 1) c (by omega), Smid (l + 1) (by omega)] at g2
    rw [show l + 3 = l + 2 + 1 by ring, Amid (l + 2) c (by omega), Smid (l + 2) (by omega)] at g3
    have hp0 : 0 < ent p T (l + 1) c := by
      rw [show l + 2 = l + 1 + 1 by ring, Amid (l + 1) c (by omega)] at hj; omega
    have g4 := hdeg' l c hc hp0
    simp only [show l + 1 + 1 = l + 2 by ring, show l + 2 + 1 = l + 3 by ring] at *
    omega
  have hconn : (CG (n + 2) k A).Connected := by
    refine cconnected (n + 2) k A (by omega) hk ?_ ?_ ?_ ?_ ?_
    · rw [Acap 0 0 (Or.inl rfl)]; simpa using hd
    · rw [Acap 0 1 (Or.inl rfl)]; simpa using hd
    · obtain ⟨c, h1, h2, h3, h4⟩ := hc2
      exact ⟨c, h1, h2, h3, by rw [show 1 = 0 + 1 by rfl, Amid 0 c (by omega)]; exact h4⟩
    · intro i hi c hc hpos
      by_cases h0 : i = 0
      · subst h0
        by_cases hc0 : c = 0
        · exact ⟨1, by omega, by omega, by rw [Acap 0 1 (Or.inl rfl)]; simpa using hd⟩
        · exact ⟨0, by omega, by omega, by rw [Acap 0 0 (Or.inl rfl)]; simpa using hd⟩
      obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      by_cases h1 : l + 1 < n
      · rw [Amid (l + 1) c h1] at hpos
        obtain ⟨c', h2, h3, h4⟩ := hcon' l c hc hpos
        exact ⟨c', h2, h3, by rw [Amid l c' (by omega)]; exact h4⟩
      · have hl : l = n - 1 := by omega
        rw [Acap (l + 1 + 1) c (Or.inr (by omega))] at hpos
        have hc2 : c = 0 ∨ c = 1 := by
          by_contra hcon
          rw [if_neg (by omega)] at hpos; omega
        have hz : ∃ c' < k, c' ≠ c ∧ 0 < ent p T (p - 1) c' := by
          rcases hc2 with rfl | rfl
          · exact hl0
          · exact hl1
        obtain ⟨c', h2, h3, h4⟩ := hz
        exact ⟨c', h2, h3, by rw [Amid l c' (by omega), hl, hlast]; exact h4⟩
    · intro c hc hpos
      rw [Acap 0 c (Or.inl rfl)] at hpos
      by_contra hcon
      rw [if_neg (by omega)] at hpos; omega
  have hne : Nonempty (Wx (n + 2) k A) := hconn.nonempty
  have hLpos : ∀ i, i < n + 2 → ∃ c < k, 0 < A i c := by
    intro i hi
    by_cases h0 : i = 0 ∨ n < i
    · exact ⟨0, by omega, by rw [Acap i 0 h0]; simpa using hd⟩
    · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      by_contra hcon
      push Not at hcon
      have hS : lsz k (ent p T) l = 0 := by
        unfold lsz
        exact sum_eq_zero fun c hc => by
          have := hcon c (mem_range.1 hc)
          rw [Amid l c (by omega)] at this; omega
      -- the next vertices downwards need a neighbour in layer `l`
      have hall : ∀ q, lsz k (ent p T) (l + q) = 0 := by
        intro q
        induction q with
        | zero => exact hS
        | succ q ih =>
          unfold lsz at ih ⊢
          refine sum_eq_zero fun c hc => ?_
          by_contra hx
          obtain ⟨c', h2, _, h4⟩ := hcon' (l + q) c (mem_range.1 hc) (Nat.pos_of_ne_zero hx)
          rw [sum_eq_zero_iff] at ih
          have := ih c' (mem_range.2 h2)
          omega
      have h5 := hall (l * p + (i0 + 1) - l + 0)
      have hge : l ≤ l * p + (i0 + 1) := le_trans (Nat.le_mul_of_pos_right l hp) (by omega)
      rw [show l + (l * p + (i0 + 1) - l + 0) = l * p + (i0 + 1) by omega] at h5
      unfold lsz at h5
      rw [sum_eq_zero_iff] at h5
      have h6 := h5 c0 (mem_range.2 hc0)
      have h7 : ent p T (l * p + (i0 + 1)) c0 = ent p T (i0 + 1) c0 := by
        unfold ent; rw [Nat.mul_comm, Nat.mul_add_mod]
      omega
  refine ⟨Wx (n + 2) k A, inferInstance, CG (n + 2) k A, inferInstance, hconn,
    ccliqueFree _ _ _, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree _ _ hlow)
    have hpA : 0 < A (i0 + 2) c0 := by
      rw [show i0 + 2 = i0 + 1 + 1 by ring, Amid (i0 + 1) c0 (by omega)]; exact hpos0
    refine (SimpleGraph.minDegree_le_degree _
      ⟨⟨i0 + 2, by omega⟩, ⟨c0, hc0⟩, ⟨0, hpA⟩⟩).trans ?_
    rw [cdegree]
    simp only
    have hsub : ({i0 + 1, i0 + 2, i0 + 3} : Finset ℕ) ⊆ range (n + 2) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
    rw [← sum_subset hsub (fun x _ hx => by
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact cnb_far k A _ _ x (by omega)), sum_insert (by simp), sum_pair (by omega)]
    have g1 := cnb_near k A (i0 + 2) c0 (i0 + 1) hc0 (by omega)
    have g2 := cnb_near k A (i0 + 2) c0 (i0 + 2) hc0 (by omega)
    have g3 := cnb_near k A (i0 + 2) c0 (i0 + 3) hc0 (by omega)
    rw [Amid i0 c0 (by omega), Smid i0 (by omega)] at g1
    rw [show i0 + 2 = i0 + 1 + 1 by ring, Amid (i0 + 1) c0 (by omega),
      Smid (i0 + 1) (by omega)] at g2
    rw [show i0 + 3 = i0 + 2 + 1 by ring, Amid (i0 + 2) c0 (by omega),
      Smid (i0 + 2) (by omega)] at g3
    simp only [show i0 + 1 + 1 = i0 + 2 by ring, show i0 + 2 + 1 = i0 + 3 by ring] at *
    omega
  · obtain ⟨c1, hc1, hp1⟩ := hLpos 0 (by omega)
    obtain ⟨c2, hc2', hp2⟩ := hLpos (n + 1) (by omega)
    let u : Wx (n + 2) k A := ⟨⟨0, by omega⟩, ⟨c1, hc1⟩, ⟨0, hp1⟩⟩
    let v : Wx (n + 2) k A := ⟨⟨n + 1, by omega⟩, ⟨c2, hc2'⟩, ⟨0, hp2⟩⟩
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u v
    have h1 := cwalk_len _ _ _ q
    have h2 := SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hconn)
      (u := u) (v := v)
    have e1 : u.1.val = 0 := rfl
    have e2 : v.1.val = n + 1 := rfl
    omega
  · have e2 : ∑ i ∈ range n, lsz k A (i + 1) = ∑ i ∈ range n, lsz k (ent p T) i :=
      sum_congr rfl fun i hi => Smid i (mem_range.1 hi)
    rw [card_Wx, sum_range_succ, sum_range_succ', Scap 0 (Or.inl rfl),
      Scap (n + 1) (Or.inr (by omega)), e2]
    omega

theorem crefute (r p t i0 c0 : ℕ) (hr : 2 ≤ r) (ht : 0 < t) (T : List (List ℕ))
    (h : CRow (2 * r - 1) p (t * ((r - 1) * (3 * r + 2))) i0 c0 T)
    (hsum : 2 * (∑ i ∈ range p, lsz (2 * r - 1) (ent p T) i) + 1 ≤ (2 * r ^ 2 - 1) * p * t) :
    ¬ EvenConjAt r (t * ((r - 1) * (3 * r + 2))) := by
  have hd0' : 0 < t * ((r - 1) * (3 * r + 2)) :=
    Nat.mul_pos ht (Nat.mul_pos (by omega) (by omega))
  refine refute_core r p t _ hr ht (fun m hm => ccapped h (by omega) hd0' m hm) ?_ hsum
  intro i
  unfold lsz ent
  simp only [Nat.add_mod_right]

/-! ### r = 2, period 7 -/
def r2G : List ℕ :=
  [1, 2, 1, 1, 1, 2, 1]
def r2A3 : List ℕ :=
  [1, 23, 12, 1, 12, 23, 1]
def r2Q3 : List ℕ :=
  [1, 12, 12, 1, 12, 12, 1]
theorem r2_3 : Row (2 * 2 - 1) 7 (3 * ((2 - 1) * (3 * 2 + 2))) r2G r2A3 r2Q3 := by
  decide +kernel
theorem r2_s3 : 2 * (∑ i ∈ range 7, per 7 r2A3 i) + 1 ≤ (2 * 2 ^ 2 - 1) * 7 * 3 := by
  decide +kernel
def r2A4 : List ℕ :=
  [1, 31, 16, 1, 16, 31, 1]
def r2Q4 : List ℕ :=
  [1, 16, 16, 1, 16, 16, 1]
theorem r2_4 : Row (2 * 2 - 1) 7 (4 * ((2 - 1) * (3 * 2 + 2))) r2G r2A4 r2Q4 := by
  decide +kernel
theorem r2_s4 : 2 * (∑ i ∈ range 7, per 7 r2A4 i) + 1 ≤ (2 * 2 ^ 2 - 1) * 7 * 4 := by
  decide +kernel
def r2A5 : List ℕ :=
  [1, 39, 20, 1, 20, 39, 1]
def r2Q5 : List ℕ :=
  [1, 20, 20, 1, 20, 20, 1]
theorem r2_5 : Row (2 * 2 - 1) 7 (5 * ((2 - 1) * (3 * 2 + 2))) r2G r2A5 r2Q5 := by
  decide +kernel
theorem r2_s5 : 2 * (∑ i ∈ range 7, per 7 r2A5 i) + 1 ≤ (2 * 2 ^ 2 - 1) * 7 * 5 := by
  decide +kernel

/-! ### r = 3, period 23 -/
def r3G : List ℕ :=
  [2, 3, 2, 2, 3, 2, 2, 3, 2, 3, 2, 3, 2, 2, 3, 2, 2, 3, 2, 3, 2, 3, 2]
def r3A3 : List ℕ :=
  [22, 51, 10, 10, 51, 22, 4, 42, 34, 7, 28, 45, 8, 17, 50, 16, 8, 46, 28, 7, 34, 42, 4]
def r3Q3 : List ℕ :=
  [11, 17, 5, 5, 17, 11, 2, 14, 17, 3, 14, 15, 4, 9, 17, 8, 4, 16, 14, 3, 17, 14, 2]
theorem r3_3 : Row (2 * 3 - 1) 23 (3 * ((3 - 1) * (3 * 3 + 2))) r3G r3A3 r3Q3 := by
  decide +kernel
theorem r3_s3 : 2 * (∑ i ∈ range 23, per 23 r3A3 i) + 1 ≤ (2 * 3 ^ 2 - 1) * 23 * 3 := by
  decide +kernel
def r3A4 : List ℕ :=
  [28, 69, 14, 12, 69, 30, 4, 56, 47, 9, 35, 62, 12, 20, 66, 24, 10, 60, 38, 9, 44, 57, 6]
def r3Q4 : List ℕ :=
  [14, 23, 7, 6, 23, 15, 2, 19, 24, 3, 18, 21, 6, 10, 22, 12, 5, 20, 19, 3, 22, 19, 3]
theorem r3_4 : Row (2 * 3 - 1) 23 (4 * ((3 - 1) * (3 * 3 + 2))) r3G r3A4 r3Q4 := by
  decide +kernel
theorem r3_s4 : 2 * (∑ i ∈ range 23, per 23 r3A4 i) + 1 ≤ (2 * 3 ^ 2 - 1) * 23 * 4 := by
  decide +kernel
def r3A5 : List ℕ :=
  [36, 84, 18, 17, 84, 37, 8, 69, 56, 13, 46, 75, 14, 28, 82, 28, 14, 75, 46, 12, 56, 70, 8]
def r3Q5 : List ℕ :=
  [18, 28, 9, 9, 28, 19, 4, 23, 28, 5, 23, 25, 7, 14, 28, 14, 7, 25, 23, 4, 28, 24, 4]
theorem r3_5 : Row (2 * 3 - 1) 23 (5 * ((3 - 1) * (3 * 3 + 2))) r3G r3A5 r3Q5 := by
  decide +kernel
theorem r3_s5 : 2 * (∑ i ∈ range 23, per 23 r3A5 i) + 1 ≤ (2 * 3 ^ 2 - 1) * 23 * 5 := by
  decide +kernel

/-! ### r = 4, period 29 -/
def r4sG : List ℕ :=
  [3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3]
def r4sA3 : List ℕ :=
  [56, 86, 6, 36, 96, 18, 18, 96, 36, 6, 86, 56, 3, 68, 72, 12, 45, 84, 18, 30, 88, 30, 18, 84,
   45, 12, 72, 68, 3]
def r4sQ3 : List ℕ :=
  [19, 22, 2, 12, 24, 6, 6, 24, 12, 2, 22, 19, 1, 17, 24, 3, 15, 21, 6, 10, 22, 10, 6, 21, 15,
   3, 24, 17, 1]
theorem r4s_3 : Row (2 * 4 - 1) 29 (3 * ((4 - 1) * (3 * 4 + 2))) r4sG r4sA3 r4sQ3 := by
  decide +kernel
theorem r4s_s3 : 2 * (∑ i ∈ range 29, per 29 r4sA3 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 29 * 3 := by
  decide +kernel

/-! ### r = 4, period 45 -/
def r4G : List ℕ :=
  [3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4,
   3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3]
def r4A4 : List ℕ :=
  [74, 115, 8, 48, 128, 24, 24, 128, 48, 8, 115, 75, 3, 91, 98, 12, 61, 116, 20, 39, 122, 38,
   21, 116, 60, 12, 100, 81, 14, 78, 102, 14, 57, 116, 24, 36, 120, 42, 21, 112, 63, 14, 95, 92,
   4]
def r4Q4 : List ℕ :=
  [25, 29, 3, 16, 32, 8, 8, 32, 16, 3, 29, 25, 1, 23, 33, 3, 21, 29, 7, 13, 31, 13, 7, 29, 20,
   4, 25, 27, 4, 26, 26, 5, 19, 29, 8, 12, 30, 14, 7, 28, 21, 4, 32, 23, 2]
theorem r4_4 : Row (2 * 4 - 1) 45 (4 * ((4 - 1) * (3 * 4 + 2))) r4G r4A4 r4Q4 := by
  decide +kernel
theorem r4_s4 : 2 * (∑ i ∈ range 45, per 45 r4A4 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 45 * 4 := by
  decide +kernel
def r4A5 : List ℕ :=
  [93, 144, 10, 60, 160, 30, 30, 161, 60, 9, 144, 93, 4, 115, 120, 15, 79, 143, 24, 51, 152, 45,
   28, 147, 72, 15, 128, 99, 16, 99, 128, 15, 72, 147, 28, 45, 152, 51, 24, 143, 79, 15, 120,
   115, 4]
def r4Q5 : List ℕ :=
  [31, 36, 4, 20, 40, 10, 10, 41, 20, 3, 36, 31, 2, 29, 40, 4, 27, 36, 8, 17, 38, 15, 10, 37,
   24, 5, 32, 33, 4, 33, 32, 5, 24, 37, 10, 15, 38, 17, 8, 36, 27, 4, 40, 29, 2]
theorem r4_5 : Row (2 * 4 - 1) 45 (5 * ((4 - 1) * (3 * 4 + 2))) r4G r4A5 r4Q5 := by
  decide +kernel
theorem r4_s5 : 2 * (∑ i ∈ range 45, per 45 r4A5 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 45 * 5 := by
  decide +kernel
def r4A6 : List ℕ :=
  [111, 172, 12, 72, 192, 36, 36, 192, 72, 12, 172, 111, 6, 137, 144, 19, 94, 171, 30, 61, 183,
   54, 33, 176, 87, 18, 155, 118, 19, 120, 153, 18, 87, 176, 33, 54, 183, 61, 30, 171, 94, 19,
   144, 137, 6]
def r4Q6 : List ℕ :=
  [37, 43, 4, 24, 48, 12, 12, 48, 24, 4, 43, 37, 2, 35, 48, 5, 32, 43, 10, 21, 46, 18, 11, 44,
   29, 6, 39, 40, 5, 40, 39, 6, 29, 44, 11, 18, 46, 21, 10, 43, 32, 5, 48, 35, 2]
theorem r4_6 : Row (2 * 4 - 1) 45 (6 * ((4 - 1) * (3 * 4 + 2))) r4G r4A6 r4Q6 := by
  decide +kernel
theorem r4_s6 : 2 * (∑ i ∈ range 45, per 45 r4A6 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 45 * 6 := by
  decide +kernel
def r4A7 : List ℕ :=
  [130, 202, 13, 84, 225, 42, 41, 226, 84, 12, 202, 131, 5, 160, 169, 22, 109, 200, 35, 71, 212,
   64, 40, 204, 101, 23, 178, 138, 24, 138, 178, 23, 101, 204, 40, 64, 212, 71, 35, 200, 109,
   22, 169, 160, 6]
def r4Q7 : List ℕ :=
  [44, 51, 5, 28, 57, 14, 14, 57, 28, 4, 51, 44, 2, 40, 57, 6, 37, 50, 12, 24, 53, 22, 14, 51,
   34, 8, 45, 46, 6, 46, 45, 8, 34, 51, 14, 22, 53, 24, 12, 50, 37, 6, 57, 40, 2]
theorem r4_7 : Row (2 * 4 - 1) 45 (7 * ((4 - 1) * (3 * 4 + 2))) r4G r4A7 r4Q7 := by
  decide +kernel
theorem r4_s7 : 2 * (∑ i ∈ range 45, per 45 r4A7 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 45 * 7 := by
  decide +kernel

/-! ### r = 5, period 22 -/
def r5sG : List ℕ :=
  [3, 2, 5, 4, 1, 4, 5, 2, 3, 6, 1, 3, 6, 3, 3, 6, 3, 3, 6, 3, 1, 6]
def r5sA3 : List ℕ :=
  [78, 2, 125, 102, 3, 102, 125, 2, 78, 150, 1, 54, 167, 11, 30, 173, 30, 11, 167, 54, 1, 150]
def r5sQ3 : List ℕ :=
  [26, 1, 25, 26, 3, 26, 25, 1, 26, 25, 1, 18, 28, 4, 10, 29, 10, 4, 28, 18, 1, 25]
theorem r5s_3 : Row (2 * 5 - 1) 22 (3 * ((5 - 1) * (3 * 5 + 2))) r5sG r5sA3 r5sQ3 := by
  decide +kernel
theorem r5s_s3 : 2 * (∑ i ∈ range 22, per 22 r5sA3 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 22 * 3 := by
  decide +kernel

/-! ### r = 5, period 19 -/
def r5G : List ℕ :=
  [4, 5, 4, 4, 5, 4, 4, 5, 4, 4, 5, 4, 4, 5, 4, 5, 4, 5, 4]
def r5A4 : List ℕ :=
  [103, 183, 23, 72, 195, 44, 44, 195, 72, 23, 183, 103, 12, 160, 132, 13, 132, 160, 12]
def r5Q4 : List ℕ :=
  [26, 37, 6, 18, 39, 11, 11, 39, 18, 6, 37, 26, 3, 32, 33, 3, 33, 32, 3]
theorem r5_4 : Row (2 * 5 - 1) 19 (4 * ((5 - 1) * (3 * 5 + 2))) r5G r5A4 r5Q4 := by
  decide +kernel
theorem r5_s4 : 2 * (∑ i ∈ range 19, per 19 r5A4 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 19 * 4 := by
  decide +kernel
def r5A5 : List ℕ :=
  [127, 221, 37, 92, 235, 60, 60, 235, 92, 36, 221, 128, 23, 195, 161, 25, 160, 195, 24]
def r5Q5 : List ℕ :=
  [32, 45, 10, 23, 47, 15, 15, 47, 23, 9, 45, 32, 6, 39, 41, 5, 40, 39, 6]
theorem r5_5 : Row (2 * 5 - 1) 19 (5 * ((5 - 1) * (3 * 5 + 2))) r5G r5A5 r5Q5 := by
  decide +kernel
theorem r5_s5 : 2 * (∑ i ∈ range 19, per 19 r5A5 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 19 * 5 := by
  decide +kernel
def r5A6 : List ℕ :=
  [153, 265, 43, 111, 282, 72, 72, 282, 111, 43, 265, 153, 29, 234, 192, 30, 192, 234, 29]
def r5Q6 : List ℕ :=
  [39, 53, 11, 28, 57, 18, 18, 57, 28, 11, 53, 39, 8, 47, 48, 6, 48, 47, 8]
theorem r5_6 : Row (2 * 5 - 1) 19 (6 * ((5 - 1) * (3 * 5 + 2))) r5G r5A6 r5Q6 := by
  decide +kernel
theorem r5_s6 : 2 * (∑ i ∈ range 19, per 19 r5A6 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 19 * 6 := by
  decide +kernel
def r5A7 : List ℕ :=
  [178, 311, 50, 128, 330, 84, 83, 330, 129, 50, 310, 178, 33, 274, 224, 34, 225, 274, 32]
def r5Q7 : List ℕ :=
  [45, 63, 13, 32, 66, 21, 21, 66, 33, 13, 62, 45, 9, 55, 56, 7, 57, 55, 8]
theorem r5_7 : Row (2 * 5 - 1) 19 (7 * ((5 - 1) * (3 * 5 + 2))) r5G r5A7 r5Q7 := by
  decide +kernel
theorem r5_s7 : 2 * (∑ i ∈ range 19, per 19 r5A7 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 19 * 7 := by
  decide +kernel

/-! ### r = 6, period 28 -/
def r6G : List ℕ :=
  [3, 8, 2, 3, 8, 3, 3, 8, 3, 3, 8, 3, 2, 8, 3, 4, 7, 4, 4, 6, 5, 4, 5, 6, 4, 4, 7, 3]
def r6A3 : List ℕ :=
  [92, 236, 2, 63, 256, 13, 36, 263, 34, 15, 256, 61, 4, 237, 89, 4, 208, 118, 4, 179, 147, 4,
   150, 176, 4, 121, 206, 3]
def r6Q3 : List ℕ :=
  [31, 30, 1, 21, 32, 5, 12, 33, 12, 5, 32, 21, 2, 30, 30, 1, 30, 30, 1, 30, 30, 1, 30, 30, 1,
   31, 30, 1]
theorem r6_3 : Row (2 * 6 - 1) 28 (3 * ((6 - 1) * (3 * 6 + 2))) r6G r6A3 r6Q3 := by
  decide +kernel
theorem r6_s3 : 2 * (∑ i ∈ range 28, per 28 r6A3 i) + 1 ≤ (2 * 6 ^ 2 - 1) * 28 * 3 := by
  decide +kernel
def r6A4 : List ℕ :=
  [121, 316, 3, 83, 342, 18, 46, 352, 46, 18, 342, 83, 3, 316, 121, 4, 276, 160, 4, 237, 199, 4,
   198, 238, 4, 159, 277, 4]
def r6Q4 : List ℕ :=
  [41, 40, 2, 28, 43, 6, 16, 44, 16, 6, 43, 28, 2, 40, 41, 1, 40, 40, 1, 40, 40, 1, 40, 40, 1,
   40, 40, 2]
theorem r6_4 : Row (2 * 6 - 1) 28 (4 * ((6 - 1) * (3 * 6 + 2))) r6G r6A4 r6Q4 := by
  decide +kernel
theorem r6_s4 : 2 * (∑ i ∈ range 28, per 28 r6A4 i) + 1 ≤ (2 * 6 ^ 2 - 1) * 28 * 4 := by
  decide +kernel
def r6A5 : List ℕ :=
  [150, 398, 2, 101, 431, 22, 58, 440, 57, 22, 429, 103, 3, 396, 151, 4, 346, 200, 4, 297, 249,
   4, 248, 298, 4, 199, 348, 3]
def r6Q5 : List ℕ :=
  [50, 50, 1, 34, 54, 8, 20, 55, 19, 8, 54, 35, 2, 50, 51, 1, 50, 50, 1, 50, 50, 1, 50, 50, 1,
   50, 50, 1]
theorem r6_5 : Row (2 * 6 - 1) 28 (5 * ((6 - 1) * (3 * 6 + 2))) r6G r6A5 r6Q5 := by
  decide +kernel
theorem r6_s5 : 2 * (∑ i ∈ range 28, per 28 r6A5 i) + 1 ≤ (2 * 6 ^ 2 - 1) * 28 * 5 := by
  decide +kernel

theorem case_r2 (t : ℕ) (ht : 3 ≤ t) : ¬ EvenConjAt 2 (t * ((2 - 1) * (3 * 2 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 3 + 3 ∨ t = c * 3 + 4 ∨ t = c * 3 + 5 :=
    ⟨t / 3 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl
  · exact finish 2 7 3 3 (by norm_num) (by norm_num) (by norm_num) r2_3 r2_3
      (Nat.le_of_succ_le r2_s3) r2_s3 c
  · exact finish 2 7 3 4 (by norm_num) (by norm_num) (by norm_num) r2_3 r2_4
      (Nat.le_of_succ_le r2_s3) r2_s4 c
  · exact finish 2 7 3 5 (by norm_num) (by norm_num) (by norm_num) r2_3 r2_5
      (Nat.le_of_succ_le r2_s3) r2_s5 c

theorem case_r3 (t : ℕ) (ht : 3 ≤ t) : ¬ EvenConjAt 3 (t * ((3 - 1) * (3 * 3 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 3 + 3 ∨ t = c * 3 + 4 ∨ t = c * 3 + 5 :=
    ⟨t / 3 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl
  · exact finish 3 23 3 3 (by norm_num) (by norm_num) (by norm_num) r3_3 r3_3
      (Nat.le_of_succ_le r3_s3) r3_s3 c
  · exact finish 3 23 3 4 (by norm_num) (by norm_num) (by norm_num) r3_3 r3_4
      (Nat.le_of_succ_le r3_s3) r3_s4 c
  · exact finish 3 23 3 5 (by norm_num) (by norm_num) (by norm_num) r3_3 r3_5
      (Nat.le_of_succ_le r3_s3) r3_s5 c

theorem case_r4s : ¬ EvenConjAt 4 (3 * ((4 - 1) * (3 * 4 + 2))) := by
  simpa using finish 4 29 3 3 (by norm_num) (by norm_num) (by norm_num) r4s_3 r4s_3
    (Nat.le_of_succ_le r4s_s3) r4s_s3 0

theorem case_r4 (t : ℕ) (ht : 4 ≤ t) : ¬ EvenConjAt 4 (t * ((4 - 1) * (3 * 4 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 4 + 4 ∨ t = c * 4 + 5 ∨ t = c * 4 + 6 ∨ t = c * 4 + 7 :=
    ⟨t / 4 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl | rfl
  · exact finish 4 45 4 4 (by norm_num) (by norm_num) (by norm_num) r4_4 r4_4
      (Nat.le_of_succ_le r4_s4) r4_s4 c
  · exact finish 4 45 4 5 (by norm_num) (by norm_num) (by norm_num) r4_4 r4_5
      (Nat.le_of_succ_le r4_s4) r4_s5 c
  · exact finish 4 45 4 6 (by norm_num) (by norm_num) (by norm_num) r4_4 r4_6
      (Nat.le_of_succ_le r4_s4) r4_s6 c
  · exact finish 4 45 4 7 (by norm_num) (by norm_num) (by norm_num) r4_4 r4_7
      (Nat.le_of_succ_le r4_s4) r4_s7 c

theorem case_r5s : ¬ EvenConjAt 5 (3 * ((5 - 1) * (3 * 5 + 2))) := by
  simpa using finish 5 22 3 3 (by norm_num) (by norm_num) (by norm_num) r5s_3 r5s_3
    (Nat.le_of_succ_le r5s_s3) r5s_s3 0

theorem case_r5 (t : ℕ) (ht : 4 ≤ t) : ¬ EvenConjAt 5 (t * ((5 - 1) * (3 * 5 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 4 + 4 ∨ t = c * 4 + 5 ∨ t = c * 4 + 6 ∨ t = c * 4 + 7 :=
    ⟨t / 4 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl | rfl
  · exact finish 5 19 4 4 (by norm_num) (by norm_num) (by norm_num) r5_4 r5_4
      (Nat.le_of_succ_le r5_s4) r5_s4 c
  · exact finish 5 19 4 5 (by norm_num) (by norm_num) (by norm_num) r5_4 r5_5
      (Nat.le_of_succ_le r5_s4) r5_s5 c
  · exact finish 5 19 4 6 (by norm_num) (by norm_num) (by norm_num) r5_4 r5_6
      (Nat.le_of_succ_le r5_s4) r5_s6 c
  · exact finish 5 19 4 7 (by norm_num) (by norm_num) (by norm_num) r5_4 r5_7
      (Nat.le_of_succ_le r5_s4) r5_s7 c

theorem case_r6 (t : ℕ) (ht : 3 ≤ t) : ¬ EvenConjAt 6 (t * ((6 - 1) * (3 * 6 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 3 + 3 ∨ t = c * 3 + 4 ∨ t = c * 3 + 5 :=
    ⟨t / 3 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl
  · exact finish 6 28 3 3 (by norm_num) (by norm_num) (by norm_num) r6_3 r6_3
      (Nat.le_of_succ_le r6_s3) r6_s3 c
  · exact finish 6 28 3 4 (by norm_num) (by norm_num) (by norm_num) r6_3 r6_4
      (Nat.le_of_succ_le r6_s3) r6_s4 c
  · exact finish 6 28 3 5 (by norm_num) (by norm_num) (by norm_num) r6_3 r6_5
      (Nat.le_of_succ_le r6_s3) r6_s5 c

/-! ## The general family for large `r` -/

theorem Good.smul {k p d : ℕ} {A G Q : ℕ → ℕ} (h : Good k p d A G Q) (t : ℕ) (ht : 0 < t) :
    Good k p (t * d) (fun i => t * A i) G (fun i => t * Q i) := by
  refine ⟨h.posG, fun i => Nat.mul_pos ht (h.posA i), fun i => ?_,
    fun i => Nat.mul_le_mul_left t (h.qle i), h.clq, fun i => ?_, ?_, ?_, h.g0, h.g1⟩
  · calc t * A i ≤ t * (G i * Q i) := Nat.mul_le_mul_left t (h.cls i)
      _ = G i * (t * Q i) := by ring
  · have x := Nat.mul_le_mul_left t (h.deg i)
    simp only [Nat.mul_add] at x
    exact x
  · exact Nat.mul_lt_mul_of_pos_left h.a0 ht
  · have x := Nat.mul_le_mul_left t h.a1
    simp only [Nat.mul_add] at x
    exact x

/-- A non-periodic description of a block: conditions for `i < p` and at the seam. -/
structure Blk (k p d : ℕ) (A G Q : ℕ → ℕ) : Prop where
  hp : 3 ≤ p
  posG : ∀ i, i < p → 0 < G i
  posA : ∀ i, i < p → 0 < A i
  cls : ∀ i, i < p → A i ≤ G i * Q i
  qle : ∀ i, i < p → Q i ≤ A i
  clq : ∀ i, i + 1 < p → G i + G (i + 1) ≤ k
  clqw : G (p - 1) + G 0 ≤ k
  deg : ∀ i, i + 2 < p → d + Q (i + 1) ≤ A i + A (i + 1) + A (i + 2)
  degw1 : d + Q (p - 1) ≤ A (p - 2) + A (p - 1) + A 0
  degw2 : d + Q 0 ≤ A (p - 1) + A 0 + A 1
  a0 : A 0 < d
  a1 : Q 0 + A 0 ≤ d + A 1
  g0 : 2 + G 0 ≤ k
  g1 : G (p - 1) + 2 ≤ k

theorem Blk.good {k p d : ℕ} {A G Q : ℕ → ℕ} (h : Blk k p d A G Q) :
    Good k p d (fun i => A (i % p)) (fun i => G (i % p)) (fun i => Q (i % p)) := by
  have hp := h.hp
  have hp0 : 0 < p := by omega
  have e1 : ∀ i, (i + 1) % p = if i % p + 1 = p then 0 else i % p + 1 := by
    intro i
    have hlt := Nat.mod_lt i hp0
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)]
    split_ifs with hc
    · rw [hc, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun i => h.posG _ (Nat.mod_lt i hp0), fun i => h.posA _ (Nat.mod_lt i hp0),
    fun i => h.cls _ (Nat.mod_lt i hp0), fun i => h.qle _ (Nat.mod_lt i hp0), fun i => ?_,
    fun i => ?_, ?_, ?_, ?_, fun m => ?_⟩
  · have hlt := Nat.mod_lt i hp0
    simp only [e1 i]
    split_ifs with hc
    · have : i % p = p - 1 := by omega
      rw [this]; exact h.clqw
    · exact h.clq _ (by omega)
  · have hlt := Nat.mod_lt i hp0
    have e2 : (i + 2) % p = if (i + 1) % p + 1 = p then 0 else (i + 1) % p + 1 := e1 (i + 1)
    simp only [e2, e1 i]
    by_cases hc : i % p + 1 = p
    · have hi : i % p = p - 1 := by omega
      rw [if_pos hc, if_neg (by omega), hi]
      exact h.degw2
    · rw [if_neg hc]
      by_cases hc2 : i % p + 1 + 1 = p
      · have hi : i % p = p - 2 := by omega
        rw [if_pos hc2, hi, show p - 2 + 1 = p - 1 by omega]
        exact h.degw1
      · rw [if_neg hc2]
        exact h.deg _ (by omega)
  · simpa using h.a0
  · simp only [Nat.zero_mod, Nat.mod_eq_of_lt (show 1 < p by omega)]; exact h.a1
  · simpa using h.g0
  · rw [Nat.mul_comm m p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact h.g1

/-- the value of a triple `(f, g, h)` of functions at position `3u+v` -/
def tri (f g h : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 3 = 0 then f (i / 3) else if i % 3 = 1 then g (i / 3) else h (i / 3)

theorem tri0 (f g h : ℕ → ℕ) (u : ℕ) : tri f g h (3 * u) = f u := by
  unfold tri; rw [if_pos (by omega)]; congr 1; omega
theorem tri1 (f g h : ℕ → ℕ) (u : ℕ) : tri f g h (3 * u + 1) = g u := by
  unfold tri; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
theorem tri2 (f g h : ℕ → ℕ) (u : ℕ) : tri f g h (3 * u + 2) = h u := by
  unfold tri; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega

theorem sum_tri (f g h : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (3 * n), tri f g h i = ∑ u ∈ range n, (f u + g u + h u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ, tri0, tri1, tri2]
    ring

/-- `⌈a/y⌉` -/
def cd (a y : ℕ) : ℕ := (a + y - 1) / y

theorem cd_le (a y : ℕ) (hy : 0 < y) : a ≤ cd a y * y := by
  unfold cd
  have h1 := Nat.div_add_mod (a + y - 1) y
  have h2 := Nat.mod_lt (a + y - 1) hy
  rw [Nat.mul_comm] at h1
  omega

theorem cd_pos (a y : ℕ) (hy : 0 < y) (ha : 0 < a) : 0 < cd a y :=
  Nat.div_pos (by omega) hy

theorem cd_add (a b y k : ℕ) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (h : a + b < 2 + (k - 1) * y) : cd a y + cd b y ≤ k := by
  by_contra hc
  have h1 := Nat.div_mul_le_self (a + y - 1) y
  have h2 := Nat.div_mul_le_self (b + y - 1) y
  have h3 : (k + 1) * y ≤ cd a y * y + cd b y * y := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right y (by omega)
  unfold cd at h3
  rcases k with _ | k
  · simp at h; omega
  · rw [Nat.add_sub_cancel] at h
    have : (k + 1 + 1) * y = k * y + 2 * y := by ring
    omega

section family
variable (J γ κ μ w y d : ℕ)

/-- sizes of the third layers of the arc -/
def zf (h : ℕ) : ℕ := w + h * μ + 3 * (h * (h + 1) / 2)

theorem zf_succ (h : ℕ) : zf μ w (h + 1) = zf μ w h + μ + 3 * (h + 1) := by
  unfold zf
  have : (h + 1) * (h + 1 + 1) / 2 = h * (h + 1) / 2 + (h + 1) := by
    rw [show (h + 1) * (h + 1 + 1) = h * (h + 1) + (h + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
  rw [this]; ring

theorem zf_two (h : ℕ) : 2 * zf μ w h = 2 * w + 2 * (h * μ) + 3 * (h * (h + 1)) := by
  unfold zf
  have := Nat.div_mul_cancel (Nat.even_mul_succ_self h).two_dvd
  omega

/-- sizes of the third layers of all triples -/
def Tf (u : ℕ) : ℕ := if u ≤ 2 * J then zf μ w u else zf μ w (2 * J) + (u - 2 * J) * (y - 1)

theorem Tf_le (u : ℕ) (h : u ≤ 2 * J) : Tf J μ w y u = zf μ w u := if_pos h

theorem Tf_top : Tf J μ w y (2 * J) = zf μ w (2 * J) := if_pos le_rfl

theorem Tf_succ (u : ℕ) (h : 2 * J ≤ u) : Tf J μ w y (u + 1) = Tf J μ w y u + (y - 1) := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · rw [Tf_top]; unfold Tf; rw [if_neg (by omega)]
    rw [show 2 * J + 1 - 2 * J = 1 by omega, Nat.one_mul]
  · unfold Tf
    rw [if_neg (by omega), if_neg (by omega), show u + 1 - 2 * J = (u - 2 * J) + 1 by omega,
      Nat.add_mul, Nat.one_mul]; omega

def fA0 (u : ℕ) : ℕ := if u ≤ 2 * J then zf μ w (2 * J - u) else 1
def fA1 (u : ℕ) : ℕ := if u ≤ 2 * J then d + (μ + 6 * J + κ) - zf μ w u - zf μ w (2 * J - u)
  else d - Tf J μ w y (u - 1)
def fG0 (u : ℕ) : ℕ := if u ≤ 2 * J then γ else 1
def fG1 (k u : ℕ) : ℕ := if u ≤ 2 * J then k - γ else cd (d - Tf J μ w y (u - 1)) y
def fG2 (u : ℕ) : ℕ := if u ≤ 2 * J then γ else cd (Tf J μ w y u) y
def fQ0 (u : ℕ) : ℕ := if u ≤ 2 * J then κ + 3 * (2 * J - u) else 1
def fQ1 (u : ℕ) : ℕ := if u ≤ 2 * J then μ + 6 * J + κ else y
def fQ2 (u : ℕ) : ℕ := if u ≤ 2 * J then κ + 3 * u else y

end family

/-- Every choice of the parameters that satisfies the listed inequalities gives a block. -/
theorem family_blk (J γ κ μ w y d k M : ℕ) (hJ : 0 < J) (hw : 0 < w) (hw1 : w ≤ 1 + μ)
    (hκ : κ ≤ w) (hγ : 0 < γ) (hk : 2 * γ + 1 ≤ k)
    (hx0 : w ≤ γ * κ) (hκ0 : 0 < κ) (hx1 : zf μ w (2 * J) ≤ γ * (κ + 6 * J))
    (hκ2 : κ + 6 * J ≤ zf μ w (2 * J)) (hκμ : 3 ≤ μ)
    (hB : d + (μ + 6 * J + κ) ≤ (k - γ) * (μ + 6 * J + κ) + 2 * zf μ w J)
    (hZ : 2 * zf μ w (2 * J) + y < d) (hy : 2 ≤ y) (hyZ : y ≤ zf μ w (2 * J))
    (hyk : d < 3 + (k - 2) * y) (hk3 : 3 ≤ k)
    (hβ : 2 * (μ + 6 * J + κ) ≤ d)
    (hM : 0 < M) (hM1 : zf μ w (2 * J) + (M - 1) * (y - 1) + y ≤ d)
    (hM2 : d ≤ 2 * zf μ w (2 * J) + M * (y - 1)) :
    Blk k (3 * (2 * J + 1 + M) + 1) d
      (tri (fA0 J μ w) (fA1 J κ μ w y d) (Tf J μ w y))
      (tri (fG0 J γ) (fG1 J γ μ w y d k) (fG2 J γ μ w y))
      (tri (fQ0 J κ) (fQ1 J κ μ y) (fQ2 J κ y)) := by
  set Z := zf μ w (2 * J) with hZdef
  have z0 : zf μ w 0 = w := by simp [zf]
  have zmono : ∀ a b, a ≤ b → zf μ w a ≤ zf μ w b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => rw [zf_succ]; omega
  have zw : ∀ a, w ≤ zf μ w a := fun a => by
    have := zmono 0 a (Nat.zero_le a); rwa [z0] at this
  have zZ : ∀ a, a ≤ 2 * J → zf μ w a ≤ Z := fun a ha => zmono a _ ha
  -- class sizes in the arc
  have hcls : ∀ e, e ≤ 2 * J → zf μ w e ≤ γ * (κ + 3 * e) := by
    intro e he
    have h1 := zf_two μ w e
    have h2 := zf_two μ w (2 * J)
    obtain ⟨f, hf⟩ : ∃ f, 2 * J = e + f := ⟨2 * J - e, by omega⟩
    rw [← hZdef, hf] at h2
    have hx1' : Z ≤ γ * (κ + 3 * (e + f)) := by rw [← hf]; convert hx1 using 2; ring
    zify at *
    by_contra hc
    push Not at hc
    have hef : (0 : ℤ) < e + f := by rw [← hf]; linarith
    have he0 : (0 : ℤ) ≤ e := Int.natCast_nonneg e
    have hf0 : (0 : ℤ) ≤ f := Int.natCast_nonneg f
    have a1 := mul_le_mul_of_nonneg_left hx0 hf0
    have a2 := mul_le_mul_of_nonneg_left hx1' he0
    have a3 := mul_lt_mul_of_pos_left hc hef
    have a4 : (0 : ℤ) ≤ e * f * (e + f) := by positivity
    nlinarith [a1, a2, a3, a4]
  have hconv : ∀ a b, a + b = 2 * J → 2 * zf μ w J ≤ zf μ w a + zf μ w b := by
    intro a b hab
    have h1 := zf_two μ w a
    have h2 := zf_two μ w b
    have h3 := zf_two μ w J
    zify at *
    have hb : (b : ℤ) = 2 * J - a := by linarith
    rw [hb] at h2
    nlinarith [sq_nonneg ((a : ℤ) - J)]
  have hqz : ∀ e, e ≤ 2 * J → κ + 3 * e ≤ zf μ w e := by
    intro e _
    unfold zf
    have : 3 * e ≤ e * μ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left e hκμ
    omega
  -- the edge
  have hT : ∀ n, Tf J μ w y (2 * J + n) = Z + n * (y - 1) := by
    intro n
    induction n with
    | zero => rw [Nat.add_zero, Tf_top, Nat.zero_mul, Nat.add_zero]
    | succ n ih => rw [← Nat.add_assoc, Tf_succ J μ w y _ (by omega), ih, Nat.succ_mul n (y - 1)]; omega
  have hTlow : ∀ n, n < M → Tf J μ w y (2 * J + n) + y ≤ d := by
    intro n hn
    rw [hT]
    have : n * (y - 1) ≤ (M - 1) * (y - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hTge : ∀ n, Z ≤ Tf J μ w y (2 * J + n) := by intro n; rw [hT]; omega
  have hy0 : 0 < y := by omega
  have hclqe : ∀ n, n < M → cd (d - Tf J μ w y (2 * J + n)) y
      + cd (Tf J μ w y (2 * J + n + 1)) y ≤ k := by
    intro n hn
    have h1 := hTlow n hn
    have h2 := hTge n
    have h3 := Tf_succ J μ w y (2 * J + n) (by omega)
    apply cd_add _ _ _ _ hy0 (by omega) (by omega)
    have : (k - 1) * y = (k - 2) * y + y := by
      rw [show k - 1 = k - 2 + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  -- evaluation of the functions on the two ranges
  have rng : ∀ u, u < 2 * J + 1 + M → u ≤ 2 * J ∨ ∃ n, n < M ∧ u = 2 * J + n + 1 := by
    intro u hu
    by_cases h : u ≤ 2 * J
    · exact Or.inl h
    · exact Or.inr ⟨u - 2 * J - 1, by omega, by omega⟩
  have split : ∀ i, i < 3 * (2 * J + 1 + M) + 1 → (∃ u, u < 2 * J + 1 + M ∧ i = 3 * u) ∨
      (∃ u, u < 2 * J + 1 + M ∧ i = 3 * u + 1) ∨ (∃ u, u < 2 * J + 1 + M ∧ i = 3 * u + 2) ∨
      i = 3 * (2 * J + 1 + M) := by
    intro i hi
    by_cases h : i = 3 * (2 * J + 1 + M)
    · exact Or.inr (Or.inr (Or.inr h))
    · have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases this with h3 | h3 | h3
      · exact Or.inl ⟨i / 3, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨i / 3, by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i / 3, by omega, by omega⟩))
  have arc : ∀ u, u ≤ 2 * J → fA0 J μ w u = zf μ w (2 * J - u) ∧
      fA1 J κ μ w y d u = d + (μ + 6 * J + κ) - zf μ w u - zf μ w (2 * J - u) ∧
      Tf J μ w y u = zf μ w u ∧ fG0 J γ u = γ ∧ fG1 J γ μ w y d k u = k - γ ∧
      fG2 J γ μ w y u = γ ∧ fQ0 J κ u = κ + 3 * (2 * J - u) ∧
      fQ1 J κ μ y u = μ + 6 * J + κ ∧ fQ2 J κ y u = κ + 3 * u := by
    intro u hu
    simp only [fA0, fA1, Tf, fG0, fG1, fG2, fQ0, fQ1, fQ2, if_pos hu, and_self]
  have edge : ∀ n, fA0 J μ w (2 * J + n + 1) = 1 ∧
      fA1 J κ μ w y d (2 * J + n + 1) = d - Tf J μ w y (2 * J + n) ∧
      fG0 J γ (2 * J + n + 1) = 1 ∧
      fG1 J γ μ w y d k (2 * J + n + 1) = cd (d - Tf J μ w y (2 * J + n)) y ∧
      fG2 J γ μ w y (2 * J + n + 1) = cd (Tf J μ w y (2 * J + n + 1)) y ∧
      fQ0 J κ (2 * J + n + 1) = 1 ∧ fQ1 J κ μ y (2 * J + n + 1) = y ∧
      fQ2 J κ y (2 * J + n + 1) = y := by
    intro n
    have hn : ¬ (2 * J + n + 1 ≤ 2 * J) := by omega
    simp only [fA0, fA1, fG0, fG1, fG2, fQ0, fQ1, fQ2, if_neg hn, Nat.add_sub_cancel, and_self]
  have lastu : 2 * J + 1 + M = 2 * J + M + 1 := by omega
  have ztop : ∀ a, a ≤ 2 * J → zf μ w a + zf μ w (2 * J - a) + 1 ≤ d + (μ + 6 * J + κ) := by
    intro a ha
    have h1 := zZ a ha
    have h2 := zZ (2 * J - a) (by omega)
    omega
  have hk1 : 1 ≤ k - γ := by omega
  have hBcls : ∀ a, a ≤ 2 * J →
      d + (μ + 6 * J + κ) - zf μ w a - zf μ w (2 * J - a) ≤ (k - γ) * (μ + 6 * J + κ) := by
    intro a ha
    have := hconv a (2 * J - a) (by omega)
    omega
  have hTM : d ≤ Z + Tf J μ w y (2 * J + M) := by rw [hT]; omega
  have hcdle : ∀ a, cd a y ≤ k → 0 < a → a ≤ cd a y * y := fun a _ _ => cd_le a y hy0
  constructor
  case hp => omega
  case posG =>
    intro i hi
    rcases split i hi with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | rfl
    · rw [tri0]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · rw [(arc u h).2.2.2.1]; exact hγ
      · rw [(edge n).2.2.1]; exact Nat.one_pos
    · rw [tri1]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · rw [(arc u h).2.2.2.2.1]; omega
      · rw [(edge n).2.2.2.1]; exact cd_pos _ _ hy0 (by have := hTlow n hn; omega)
    · rw [tri2]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · rw [(arc u h).2.2.2.2.2.1]; exact hγ
      · rw [(edge n).2.2.2.2.1]
        exact cd_pos _ _ hy0 (by have := hTge (n + 1); rw [← Nat.add_assoc] at this; omega)
    · rw [tri0, lastu, (edge M).2.2.1]; exact Nat.one_pos
  case posA =>
    intro i hi
    rcases split i hi with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | rfl
    · rw [tri0]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · rw [(arc u h).1]; exact lt_of_lt_of_le hw (zw _)
      · rw [(edge n).1]; exact Nat.one_pos
    · rw [tri1]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · rw [(arc u h).2.1]; have := ztop u h; omega
      · rw [(edge n).2.1]; have := hTlow n hn; omega
    · rw [tri2]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · rw [(arc u h).2.2.1]; exact lt_of_lt_of_le hw (zw _)
      · have := hTge (n + 1); rw [← Nat.add_assoc] at this; omega
    · rw [tri0, lastu, (edge M).1]; exact Nat.one_pos
  case cls =>
    intro i hi
    rcases split i hi with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | rfl
    · rw [tri0, tri0, tri0]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.1, a.2.2.2.1, a.2.2.2.2.2.2.1]; exact hcls _ (by omega)
      · have a := edge n
        rw [a.1, a.2.2.1, a.2.2.2.2.2.1]
    · rw [tri1, tri1, tri1]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.2.1, a.2.2.2.2.1, a.2.2.2.2.2.2.2.1]; exact hBcls u h
      · have a := edge n
        rw [a.2.1, a.2.2.2.1, a.2.2.2.2.2.2.1]; exact cd_le _ _ hy0
    · rw [tri2, tri2, tri2]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2]; exact hcls _ h
      · have a := edge n
        rw [a.2.2.2.2.1, a.2.2.2.2.2.2.2]; exact cd_le _ _ hy0
    · have a := edge M
      rw [tri0, tri0, tri0, lastu, a.1, a.2.2.1, a.2.2.2.2.2.1]
  case qle =>
    intro i hi
    rcases split i hi with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | rfl
    · rw [tri0, tri0]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.1, a.2.2.2.2.2.2.1]; exact hqz _ (by omega)
      · have a := edge n
        rw [a.1, a.2.2.2.2.2.1]
    · rw [tri1, tri1]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.2.1, a.2.2.2.2.2.2.2.1]
        have h1 := zZ u h
        have h2 := zZ (2 * J - u) (by omega)
        omega
      · have a := edge n
        rw [a.2.1, a.2.2.2.2.2.2.1]; have := hTlow n hn; omega
    · rw [tri2, tri2]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.2.2.1, a.2.2.2.2.2.2.2.2]; exact hqz _ h
      · have a := edge n
        rw [a.2.2.2.2.2.2.2]; have := hTge (n + 1); rw [← Nat.add_assoc] at this; omega
    · have a := edge M
      rw [tri0, tri0, lastu, a.1, a.2.2.2.2.2.1]
  case clq =>
    intro i hi
    rcases split i (by omega) with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | rfl
    · rw [tri0, tri1]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.2.2.2.1, a.2.2.2.2.1]; omega
      · have a := edge n
        have h1 := hclqe n hn
        have h2 : 0 < cd (Tf J μ w y (2 * J + n + 1)) y :=
          cd_pos _ _ hy0 (by have := hTge (n + 1); rw [← Nat.add_assoc] at this; omega)
        rw [a.2.2.1, a.2.2.2.1]; omega
    · rw [show 3 * u + 1 + 1 = 3 * u + 2 by ring, tri1, tri2]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.2.2.2.2.1, a.2.2.2.2.2.1]; omega
      · have a := edge n
        rw [a.2.2.2.1, a.2.2.2.2.1]; exact hclqe n hn
    · rw [show 3 * u + 2 + 1 = 3 * (u + 1) by ring, tri2, tri0]
      have h0 : fG0 J γ (u + 1) ≤ γ := by unfold fG0; split_ifs <;> omega
      rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.2.2.2.2.2.1]; omega
      · have a := edge n
        have b := (edge (n + 1)).2.2.1
        rw [show 2 * J + (n + 1) + 1 = 2 * J + n + 1 + 1 by ring] at b
        have h1 := hclqe n hn
        have h2 : 0 < cd (d - Tf J μ w y (2 * J + n)) y :=
          cd_pos _ _ hy0 (by have := hTlow n hn; omega)
        rw [a.2.2.2.2.1, b]; omega
    · omega
  case clqw =>
    rw [Nat.add_sub_cancel, tri0, lastu, (edge M).2.2.1]
    have : tri (fG0 J γ) (fG1 J γ μ w y d k) (fG2 J γ μ w y) 0 = fG0 J γ 0 := tri0 _ _ _ 0
    rw [this, (arc 0 (Nat.zero_le _)).2.2.2.1]; omega
  case deg =>
    intro i hi
    rcases split i (by omega) with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | rfl
    · rw [tri0, tri1, tri1, tri2]; rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.1, a.2.1, a.2.2.1, a.2.2.2.2.2.2.2.1]; have := ztop u h; omega
      · have a := edge n
        have h1 := hTlow n hn
        have h3 := Tf_succ J μ w y (2 * J + n) (by omega)
        rw [a.1, a.2.1, a.2.2.2.2.2.2.1]; omega
    · rw [show 3 * u + 1 + 1 = 3 * u + 2 by ring, show 3 * u + 1 + 2 = 3 * (u + 1) by ring,
        tri1, tri2, tri2, tri0]
      rcases rng u hu with h | ⟨n, hn, rfl⟩
      · have a := arc u h
        rw [a.2.1, a.2.2.1, a.2.2.2.2.2.2.2.2]
        have h1 := ztop u h
        by_cases h2 : u + 1 ≤ 2 * J
        · have b := arc (u + 1) h2
          have h3 := zf_succ μ w (2 * J - (u + 1))
          rw [show 2 * J - (u + 1) + 1 = 2 * J - u by omega] at h3
          rw [b.1]; omega
        · have hu2 : u = 2 * J := by omega
          subst hu2
          have b := (edge 0).1
          rw [Nat.add_zero] at b
          rw [b]
          rw [Nat.sub_self, z0] at h1 ⊢
          omega
      · have a := edge n
        have b := (edge (n + 1)).1
        rw [show 2 * J + (n + 1) + 1 = 2 * J + n + 1 + 1 by ring] at b
        have h1 := hTlow n hn
        have h3 := Tf_succ J μ w y (2 * J + n) (by omega)
        rw [a.2.1, a.2.2.2.2.2.2.2, b]; omega
    · have hu1 : u + 1 < 2 * J + 1 + M := by omega
      rw [show 3 * u + 2 + 1 = 3 * (u + 1) by ring, show 3 * u + 2 + 2 = 3 * (u + 1) + 1 by ring,
        tri2, tri0, tri0, tri1]
      rcases rng (u + 1) hu1 with h | ⟨n, hn, hn2⟩
      · have a := arc (u + 1) h
        have b := arc u (by omega)
        have h1 := ztop (u + 1) h
        have h3 := zf_succ μ w u
        rw [a.1, a.2.1, a.2.2.2.2.2.2.1, b.2.2.1]; omega
      · have hu2 : u = 2 * J + n := by omega
        subst hu2
        have a := edge n
        have h1 := hTlow n hn
        rw [a.1, a.2.1, a.2.2.2.2.2.1]; omega
    · omega
  case degw1 =>
    rw [Nat.add_sub_cancel, show 3 * (2 * J + 1 + M) + 1 - 2 = 3 * (2 * J + M) + 2 by omega,
      tri2, tri0, tri0, lastu, (edge M).1, (edge M).2.2.2.2.2.1]
    have : tri (fA0 J μ w) (fA1 J κ μ w y d) (Tf J μ w y) 0 = fA0 J μ w 0 := tri0 _ _ _ 0
    rw [this, (arc 0 (Nat.zero_le _)).1, Nat.sub_zero]; omega
  case degw2 =>
    have e0 : ∀ f g h : ℕ → ℕ, tri f g h 0 = f 0 := fun f g h => tri0 f g h 0
    have e1 : ∀ f g h : ℕ → ℕ, tri f g h 1 = g 0 := fun f g h => tri1 f g h 0
    have a := arc 0 (Nat.zero_le _)
    rw [Nat.add_sub_cancel, tri0, lastu, (edge M).1, e0, e0, e1, a.1, a.2.1, a.2.2.2.2.2.2.1]
    have h1 := ztop 0 (Nat.zero_le _)
    rw [Nat.sub_zero, z0] at *
    omega
  case a0 =>
    have e0 : ∀ f g h : ℕ → ℕ, tri f g h 0 = f 0 := fun f g h => tri0 f g h 0
    rw [e0, (arc 0 (Nat.zero_le _)).1, Nat.sub_zero]; omega
  case a1 =>
    have e0 : ∀ f g h : ℕ → ℕ, tri f g h 0 = f 0 := fun f g h => tri0 f g h 0
    have a := arc 0 (Nat.zero_le _)
    rw [e0, e0, a.1, a.2.2.2.2.2.2.1, Nat.sub_zero]; omega
  case g0 =>
    have e0 : ∀ f g h : ℕ → ℕ, tri f g h 0 = f 0 := fun f g h => tri0 f g h 0
    rw [e0, (arc 0 (Nat.zero_le _)).2.2.2.1]; omega
  case g1 =>
    rw [Nat.add_sub_cancel, tri0, lastu, (edge M).2.2.1]; omega

theorem family_sum (J κ μ w y d M : ℕ) 
    (hZ : 2 * zf μ w (2 * J) + y < d) (hy : 2 ≤ y)
    (hM1 : zf μ w (2 * J) + (M - 1) * (y - 1) + y ≤ d) :
    ∑ i ∈ range (3 * (2 * J + 1 + M) + 1), tri (fA0 J μ w) (fA1 J κ μ w y d) (Tf J μ w y) i
      = (2 * J + 1) * (d + (μ + 6 * J + κ)) + M * (d + y) + 1 := by
  have zmono : ∀ a b, a ≤ b → zf μ w a ≤ zf μ w b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => rw [zf_succ]; omega
  have hT : ∀ n, Tf J μ w y (2 * J + n) = zf μ w (2 * J) + n * (y - 1) := by
    intro n
    induction n with
    | zero => rw [Nat.add_zero, Tf_top, Nat.zero_mul, Nat.add_zero]
    | succ n ih => rw [← Nat.add_assoc, Tf_succ J μ w y _ (by omega), ih, Nat.succ_mul n (y - 1)]; omega
  rw [sum_range_succ, sum_tri, tri0, sum_range_add]
  have h1 : ∀ u ∈ range (2 * J + 1), fA0 J μ w u + fA1 J κ μ w y d u + Tf J μ w y u
      = d + (μ + 6 * J + κ) := by
    intro u hu
    have hu' : u ≤ 2 * J := by rw [mem_range] at hu; omega
    simp only [fA0, fA1, Tf, if_pos hu']
    have h1 := zmono u _ hu'
    have h2 := zmono (2 * J - u) (2 * J) (by omega)
    omega
  have h2 : ∀ n ∈ range M, fA0 J μ w (2 * J + 1 + n) + fA1 J κ μ w y d (2 * J + 1 + n)
      + Tf J μ w y (2 * J + 1 + n) = d + y := by
    intro n hn
    rw [mem_range] at hn
    have hc : ¬ (2 * J + 1 + n ≤ 2 * J) := by omega
    have e : 2 * J + 1 + n - 1 = 2 * J + n := by omega
    have h3 := Tf_succ J μ w y (2 * J + n) (by omega)
    rw [show 2 * J + n + 1 = 2 * J + 1 + n by ring] at h3
    simp only [fA0, fA1, if_neg hc, e]
    have h4 : n * (y - 1) ≤ (M - 1) * (y - 1) := Nat.mul_le_mul_right _ (by omega)
    have h5 := hT n
    omega
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, card_range, card_range]
  simp only [smul_eq_mul, fA0]
  rw [if_neg (by omega)]

set_option maxHeartbeats 1000000 in
/-- The family refutes the conjecture whenever the parameters satisfy finitely many
polynomial inequalities. -/
theorem family_refute (r J γ κ μ y : ℕ) (Z z d : ℕ) (hr : 3 ≤ r)
    (hd : d = (r - 1) * (3 * r + 2)) (hZz : Z = μ + 1 + 2 * J * μ + 3 * (J * (2 * J + 1)))
    (hzJ : z = 2 * (μ + 1) + 2 * (J * μ) + 3 * (J * (J + 1)))
    (hJ : 0 < J) (hκ : κ ≤ μ + 1) (hγ : 0 < γ) (hk : 2 * γ + 1 ≤ 2 * r - 1)
    (hx0 : μ + 1 ≤ γ * κ) (hκ0 : 0 < κ) (hx1 : Z ≤ γ * (κ + 6 * J))
    (hκ2 : κ + 6 * J ≤ Z) (hκμ : 3 ≤ μ)
    (hB : d + (μ + 6 * J + κ) ≤ (2 * r - 1 - γ) * (μ + 6 * J + κ) + z)
    (hZ : 2 * Z + y < d) (hy : 2 ≤ y) (hyZ : y ≤ Z) (hyk : d < 3 + (2 * r - 3) * y)
    (hβ : 2 * (μ + 6 * J + κ) ≤ d) (hyr : 2 * r + 1 ≤ 2 * y)
    (hD : ((y : ℤ) - 1) * ((2 * J + 1) * (2 * (μ + 6 * J + κ) - 2 * r - 1) - 2 * r ^ 2 + 3)
      + (2 * y - 2 * r - 1) * (d - 2 * Z + y - 2) < 0) (t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt r (t * ((r - 1) * (3 * r + 2))) := by
  have e1 : zf μ (μ + 1) (2 * J) = Z := by
    have := zf_two μ (μ + 1) (2 * J)
    have e : 3 * (2 * J * (2 * J + 1)) = 2 * (3 * (J * (2 * J + 1))) := by ring
    rw [e] at this
    omega
  have e2 : 2 * zf μ (μ + 1) J = z := by rw [zf_two, hzJ]
  obtain ⟨M, hM⟩ : ∃ M, M = (d - 2 * Z + (y - 2)) / (y - 1) := ⟨_, rfl⟩
  have hy1 : 0 < y - 1 := by omega
  have m1 : M * (y - 1) ≤ d - 2 * Z + (y - 2) := by rw [hM]; exact Nat.div_mul_le_self _ _
  have m2 : d - 2 * Z ≤ M * (y - 1) := by
    have h1 := Nat.div_add_mod (d - 2 * Z + (y - 2)) (y - 1)
    have h2 := Nat.mod_lt (d - 2 * Z + (y - 2)) hy1
    rw [← hM, Nat.mul_comm] at h1
    omega
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at m2; omega
    · exact h
  have m3 : (M - 1) * (y - 1) + (y - 1) = M * (y - 1) := by
    obtain ⟨M', rfl⟩ : ∃ x, M = x + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul]
  have hM1 : zf μ (μ + 1) (2 * J) + (M - 1) * (y - 1) + y ≤ d := by rw [e1]; omega
  have hb := family_blk J γ κ μ (μ + 1) y d (2 * r - 1) M hJ (by omega) (by omega) hκ hγ hk hx0 hκ0
    (by rw [e1]; exact hx1) (by rw [e1]; exact hκ2) hκμ (by rw [e2]; exact hB)
    (by rw [e1]; exact hZ) hy (by rw [e1]; exact hyZ)
    (by rw [show 2 * r - 1 - 2 = 2 * r - 3 by omega]; exact hyk) (by omega) hβ hM0 hM1
    (by rw [e1]; omega)
  have hs := family_sum J κ μ (μ + 1) y d M (by rw [e1]; exact hZ) hy hM1
  have hg := hb.good.smul t ht
  subst hd
  refine refute r _ t (by omega) ht (by omega) _ _ _ (fun i => ?_) hg ?_
  · simp only [Nat.add_mod_right]
  · rw [← mul_sum]
    have e3 : ∑ i ∈ range (3 * (2 * J + 1 + M) + 1), tri (fA0 J μ (μ + 1))
          (fA1 J κ μ (μ + 1) y ((r - 1) * (3 * r + 2))) (Tf J μ (μ + 1) y)
          (i % (3 * (2 * J + 1 + M) + 1))
        = (2 * J + 1) * ((r - 1) * (3 * r + 2) + (μ + 6 * J + κ))
          + M * ((r - 1) * (3 * r + 2) + y) + 1 := by
      rw [← hs]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.mod_eq_of_lt (mem_range.1 hi)]
    rw [e3]
    set d := (r - 1) * (3 * r + 2) with hdd
    have hdz : (d : ℤ) = 3 * r ^ 2 - r - 2 := by
      rw [hdd]; push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; ring
    have hr2 : 1 ≤ 2 * r ^ 2 := by nlinarith
    have key : 2 * ((2 * J + 1) * (d + (μ + 6 * J + κ)) + M * (d + y) + 1) + 1
        ≤ (2 * r ^ 2 - 1) * (3 * (2 * J + 1 + M) + 1) := by
      have m1' : (M : ℤ) * (y - 1) ≤ d - 2 * Z + y - 2 := by
        have h2 : ((M * (y - 1) : ℕ) : ℤ) ≤ ((d - 2 * Z + (y - 2) : ℕ) : ℤ) := by exact_mod_cast m1
        push_cast [Nat.cast_sub (show 1 ≤ y by omega), Nat.cast_sub (show 2 ≤ y by omega),
          Nat.cast_sub (show 2 * Z ≤ d by omega)] at h2
        linarith
      have hyr' : (0 : ℤ) ≤ 2 * y - 2 * r - 1 := by
        have : (2 * r + 1 : ℤ) ≤ 2 * y := by exact_mod_cast hyr
        linarith
      have h3 := mul_le_mul_of_nonneg_left m1' hyr'
      have h4 : ((y : ℤ) - 1) * ((2 * J + 1) * (2 * (μ + 6 * J + κ) - 2 * r - 1) - 2 * r ^ 2 + 3
          + M * (2 * y - 2 * r - 1)) < 0 := by
        have e5 : ((y : ℤ) - 1) * ((2 * J + 1) * (2 * (μ + 6 * J + κ) - 2 * r - 1) - 2 * r ^ 2 + 3
            + M * (2 * y - 2 * r - 1)) = ((y : ℤ) - 1) * ((2 * J + 1) * (2 * (μ + 6 * J + κ)
            - 2 * r - 1) - 2 * r ^ 2 + 3) + (2 * y - 2 * r - 1) * (M * (y - 1)) := by ring
        rw [e5]; linarith
      have hy1' : (0 : ℤ) < y - 1 := by
        have : (2 : ℤ) ≤ y := by exact_mod_cast hy
        linarith
      have h5 := neg_of_mul_neg_right h4 hy1'.le
      have h6 := Int.add_one_le_iff.2 h5
      zify [hr2]
      rw [hdz]
      have e7 : (2 * (r : ℤ) ^ 2 - 1) * (3 * (2 * J + 1 + M) + 1) -
          (2 * ((2 * J + 1) * (3 * (r : ℤ) ^ 2 - r - 2 + (μ + 6 * J + κ))
            + M * (3 * (r : ℤ) ^ 2 - r - 2 + y) + 1) + 1)
          = -((2 * J + 1) * (2 * (μ + 6 * J + κ) - 2 * r - 1) - 2 * r ^ 2 + 3
            + M * (2 * y - 2 * r - 1) + 1) := by ring
      linarith
    calc 2 * (t * ((2 * J + 1) * (d + (μ + 6 * J + κ)) + M * (d + y) + 1)) + 1
        ≤ t * (2 * ((2 * J + 1) * (d + (μ + 6 * J + κ)) + M * (d + y) + 1) + 1) := by
          generalize (2 * J + 1) * (d + (μ + 6 * J + κ)) + M * (d + y) + 1 = X
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]; omega
      _ ≤ t * ((2 * r ^ 2 - 1) * (3 * (2 * J + 1 + M) + 1)) := Nat.mul_le_mul_left t key
      _ = (2 * r ^ 2 - 1) * (3 * (2 * J + 1 + M) + 1) * t := by ring

/-- the same statement without truncated subtraction -/
theorem family_refute' (r J γ δ κ μ y Z z d : ℕ) (hr : 3 ≤ r)
    (hd : d + r + 2 = 3 * r ^ 2) (hδ : γ + δ + 1 = 2 * r)
    (hZz : Z = μ + 1 + 2 * J * μ + 3 * (J * (2 * J + 1)))
    (hzJ : z = 2 * (μ + 1) + 2 * (J * μ) + 3 * (J * (J + 1)))
    (hJ : 0 < J) (hκ : κ ≤ μ + 1) (hγ : 0 < γ) (hk : γ < δ + 0)
    (hx0 : μ + 1 ≤ γ * κ) (hκ0 : 0 < κ) (hx1 : Z ≤ γ * (κ + 6 * J))
    (hκ2 : κ + 6 * J ≤ Z) (hκμ : 3 ≤ μ)
    (hB : d + (μ + 6 * J + κ) ≤ δ * (μ + 6 * J + κ) + z)
    (hZ : 2 * Z + y < d) (hy : 2 ≤ y) (hyZ : y ≤ Z) (hyk : d + 3 * y < 3 + 2 * r * y)
    (hβ : 2 * (μ + 6 * J + κ) ≤ d) (hyr : 2 * r + 1 ≤ 2 * y)
    (hD : ((y : ℤ) - 1) * ((2 * J + 1) * (2 * (μ + 6 * J + κ) - 2 * r - 1) - 2 * r ^ 2 + 3)
      + (2 * y - 2 * r - 1) * (d - 2 * Z + y - 2) < 0) (t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt r (t * ((r - 1) * (3 * r + 2))) := by
  have hd' : d = (r - 1) * (3 * r + 2) := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have : 3 * (s + 1) ^ 2 = s * (3 * (s + 1) + 2) + (s + 1) + 2 := by ring
    omega
  refine family_refute r J γ κ μ y Z z d hr hd' hZz hzJ hJ hκ hγ (by omega) hx0 hκ0 hx1 hκ2 hκμ
    ?_ hZ hy hyZ ?_ hβ hyr hD t ht
  · rw [show 2 * r - 1 - γ = δ by omega]; exact hB
  · have : 2 * r * y = (2 * r - 3) * y + 3 * y := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

theorem class_66 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (66 + 40 * n) (t * (((66 + 40 * n) - 1) * (3 * (66 + 40 * n) + 2))) := by
  refine family_refute' (66 + 40 * n) (7 + 5 * n) (32 + 18 * n) (99 + 62 * n) (3 + 1 * n) (74 + 39 * n) (101 + 60 * n)
    (1426 + 1760 * n + 540 * n ^ 2) (1354 + 1589 * n + 465 * n ^ 2) (13000 + 15800 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_67 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (67 + 40 * n) (t * (((67 + 40 * n) - 1) * (3 * (67 + 40 * n) + 2))) := by
  refine family_refute' (67 + 40 * n) (9 + 5 * n) (29 + 18 * n) (104 + 62 * n) (3 + 1 * n) (59 + 39 * n) (103 + 60 * n)
    (1635 + 1886 * n + 540 * n ^ 2) (1452 + 1655 * n + 465 * n ^ 2) (13398 + 16040 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_68 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (68 + 40 * n) (t * (((68 + 40 * n) - 1) * (3 * (68 + 40 * n) + 2))) := by
  refine family_refute' (68 + 40 * n) (10 + 5 * n) (29 + 18 * n) (106 + 62 * n) (2 + 1 * n) (55 + 39 * n) (104 + 60 * n)
    (1786 + 1984 * n + 540 * n ^ 2) (1542 + 1723 * n + 465 * n ^ 2) (13802 + 16280 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_69 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (69 + 40 * n) (t * (((69 + 40 * n) - 1) * (3 * (69 + 40 * n) + 2))) := by
  refine family_refute' (69 + 40 * n) (10 + 5 * n) (30 + 18 * n) (107 + 62 * n) (2 + 1 * n) (58 + 39 * n) (106 + 60 * n)
    (1849 + 2014 * n + 540 * n ^ 2) (1608 + 1753 * n + 465 * n ^ 2) (14212 + 16520 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_70 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (70 + 40 * n) (t * (((70 + 40 * n) - 1) * (3 * (70 + 40 * n) + 2))) := by
  refine family_refute' (70 + 40 * n) (8 + 5 * n) (33 + 18 * n) (106 + 62 * n) (3 + 1 * n) (74 + 39 * n) (107 + 60 * n)
    (1667 + 1898 * n + 540 * n ^ 2) (1550 + 1697 * n + 465 * n ^ 2) (14628 + 16760 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_71 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (71 + 40 * n) (t * (((71 + 40 * n) - 1) * (3 * (71 + 40 * n) + 2))) := by
  refine family_refute' (71 + 40 * n) (10 + 5 * n) (31 + 18 * n) (110 + 62 * n) (2 + 1 * n) (61 + 39 * n) (109 + 60 * n)
    (1912 + 2044 * n + 540 * n ^ 2) (1674 + 1783 * n + 465 * n ^ 2) (15050 + 17000 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_72 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (72 + 40 * n) (t * (((72 + 40 * n) - 1) * (3 * (72 + 40 * n) + 2))) := by
  refine family_refute' (72 + 40 * n) (9 + 5 * n) (33 + 18 * n) (110 + 62 * n) (3 + 1 * n) (70 + 39 * n) (110 + 60 * n)
    (1844 + 1996 * n + 540 * n ^ 2) (1672 + 1765 * n + 465 * n ^ 2) (15478 + 17240 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_73 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (73 + 40 * n) (t * (((73 + 40 * n) - 1) * (3 * (73 + 40 * n) + 2))) := by
  refine family_refute' (73 + 40 * n) (8 + 5 * n) (35 + 18 * n) (110 + 62 * n) (3 + 1 * n) (80 + 39 * n) (112 + 60 * n)
    (1769 + 1958 * n + 540 * n ^ 2) (1658 + 1757 * n + 465 * n ^ 2) (15912 + 17480 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_74 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (74 + 40 * n) (t * (((74 + 40 * n) - 1) * (3 * (74 + 40 * n) + 2))) := by
  refine family_refute' (74 + 40 * n) (10 + 5 * n) (32 + 18 * n) (115 + 62 * n) (3 + 1 * n) (65 + 39 * n) (113 + 60 * n)
    (1996 + 2084 * n + 540 * n ^ 2) (1762 + 1823 * n + 465 * n ^ 2) (16352 + 17720 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_75 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (75 + 40 * n) (t * (((75 + 40 * n) - 1) * (3 * (75 + 40 * n) + 2))) := by
  refine family_refute' (75 + 40 * n) (11 + 5 * n) (32 + 18 * n) (117 + 62 * n) (2 + 1 * n) (61 + 39 * n) (115 + 60 * n)
    (2163 + 2182 * n + 540 * n ^ 2) (1862 + 1891 * n + 465 * n ^ 2) (16798 + 17960 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_76 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (76 + 40 * n) (t * (((76 + 40 * n) - 1) * (3 * (76 + 40 * n) + 2))) := by
  refine family_refute' (76 + 40 * n) (10 + 5 * n) (34 + 18 * n) (117 + 62 * n) (3 + 1 * n) (70 + 39 * n) (116 + 60 * n)
    (2101 + 2134 * n + 540 * n ^ 2) (1872 + 1873 * n + 465 * n ^ 2) (17250 + 18200 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_77 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (77 + 40 * n) (t * (((77 + 40 * n) - 1) * (3 * (77 + 40 * n) + 2))) := by
  refine family_refute' (77 + 40 * n) (9 + 5 * n) (36 + 18 * n) (117 + 62 * n) (3 + 1 * n) (80 + 39 * n) (118 + 60 * n)
    (2034 + 2096 * n + 540 * n ^ 2) (1872 + 1865 * n + 465 * n ^ 2) (17708 + 18440 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_78 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (78 + 40 * n) (t * (((78 + 40 * n) - 1) * (3 * (78 + 40 * n) + 2))) := by
  refine family_refute' (78 + 40 * n) (11 + 5 * n) (34 + 18 * n) (121 + 62 * n) (2 + 1 * n) (67 + 39 * n) (119 + 60 * n)
    (2301 + 2242 * n + 540 * n ^ 2) (2006 + 1951 * n + 465 * n ^ 2) (18172 + 18680 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_79 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (79 + 40 * n) (t * (((79 + 40 * n) - 1) * (3 * (79 + 40 * n) + 2))) := by
  refine family_refute' (79 + 40 * n) (10 + 5 * n) (36 + 18 * n) (121 + 62 * n) (3 + 1 * n) (76 + 39 * n) (121 + 60 * n)
    (2227 + 2194 * n + 540 * n ^ 2) (2004 + 1933 * n + 465 * n ^ 2) (18642 + 18920 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_80 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (80 + 40 * n) (t * (((80 + 40 * n) - 1) * (3 * (80 + 40 * n) + 2))) := by
  refine family_refute' (80 + 40 * n) (9 + 5 * n) (38 + 18 * n) (121 + 62 * n) (3 + 1 * n) (86 + 39 * n) (122 + 60 * n)
    (2148 + 2156 * n + 540 * n ^ 2) (1992 + 1925 * n + 465 * n ^ 2) (19118 + 19160 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_81 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (81 + 40 * n) (t * (((81 + 40 * n) - 1) * (3 * (81 + 40 * n) + 2))) := by
  refine family_refute' (81 + 40 * n) (11 + 5 * n) (35 + 18 * n) (126 + 62 * n) (3 + 1 * n) (71 + 39 * n) (124 + 60 * n)
    (2393 + 2282 * n + 540 * n ^ 2) (2102 + 1991 * n + 465 * n ^ 2) (19600 + 19400 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_82 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (82 + 40 * n) (t * (((82 + 40 * n) - 1) * (3 * (82 + 40 * n) + 2))) := by
  refine family_refute' (82 + 40 * n) (12 + 5 * n) (35 + 18 * n) (128 + 62 * n) (2 + 1 * n) (67 + 39 * n) (125 + 60 * n)
    (2576 + 2380 * n + 540 * n ^ 2) (2212 + 2059 * n + 465 * n ^ 2) (20088 + 19640 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_83 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (83 + 40 * n) (t * (((83 + 40 * n) - 1) * (3 * (83 + 40 * n) + 2))) := by
  refine family_refute' (83 + 40 * n) (12 + 5 * n) (36 + 18 * n) (129 + 62 * n) (2 + 1 * n) (70 + 39 * n) (127 + 60 * n)
    (2651 + 2410 * n + 540 * n ^ 2) (2290 + 2089 * n + 465 * n ^ 2) (20582 + 19880 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_84 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (84 + 40 * n) (t * (((84 + 40 * n) - 1) * (3 * (84 + 40 * n) + 2))) := by
  refine family_refute' (84 + 40 * n) (10 + 5 * n) (39 + 18 * n) (128 + 62 * n) (3 + 1 * n) (86 + 39 * n) (128 + 60 * n)
    (2437 + 2294 * n + 540 * n ^ 2) (2224 + 2033 * n + 465 * n ^ 2) (21082 + 20120 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_85 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (85 + 40 * n) (t * (((85 + 40 * n) - 1) * (3 * (85 + 40 * n) + 2))) := by
  refine family_refute' (85 + 40 * n) (12 + 5 * n) (37 + 18 * n) (132 + 62 * n) (2 + 1 * n) (73 + 39 * n) (130 + 60 * n)
    (2726 + 2440 * n + 540 * n ^ 2) (2368 + 2119 * n + 465 * n ^ 2) (21588 + 20360 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_86 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (86 + 40 * n) (t * (((86 + 40 * n) - 1) * (3 * (86 + 40 * n) + 2))) := by
  refine family_refute' (86 + 40 * n) (11 + 5 * n) (39 + 18 * n) (132 + 62 * n) (3 + 1 * n) (82 + 39 * n) (131 + 60 * n)
    (2646 + 2392 * n + 540 * n ^ 2) (2366 + 2101 * n + 465 * n ^ 2) (22100 + 20600 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_87 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (87 + 40 * n) (t * (((87 + 40 * n) - 1) * (3 * (87 + 40 * n) + 2))) := by
  refine family_refute' (87 + 40 * n) (10 + 5 * n) (41 + 18 * n) (132 + 62 * n) (3 + 1 * n) (92 + 39 * n) (133 + 60 * n)
    (2563 + 2354 * n + 540 * n ^ 2) (2356 + 2093 * n + 465 * n ^ 2) (22618 + 20840 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_88 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (88 + 40 * n) (t * (((88 + 40 * n) - 1) * (3 * (88 + 40 * n) + 2))) := by
  refine family_refute' (88 + 40 * n) (12 + 5 * n) (38 + 18 * n) (137 + 62 * n) (3 + 1 * n) (77 + 39 * n) (134 + 60 * n)
    (2826 + 2480 * n + 540 * n ^ 2) (2472 + 2159 * n + 465 * n ^ 2) (23142 + 21080 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_89 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (89 + 40 * n) (t * (((89 + 40 * n) - 1) * (3 * (89 + 40 * n) + 2))) := by
  refine family_refute' (89 + 40 * n) (13 + 5 * n) (38 + 18 * n) (139 + 62 * n) (2 + 1 * n) (73 + 39 * n) (136 + 60 * n)
    (3025 + 2578 * n + 540 * n ^ 2) (2592 + 2227 * n + 465 * n ^ 2) (23672 + 21320 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_90 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (90 + 40 * n) (t * (((90 + 40 * n) - 1) * (3 * (90 + 40 * n) + 2))) := by
  refine family_refute' (90 + 40 * n) (10 + 5 * n) (43 + 18 * n) (136 + 62 * n) (3 + 1 * n) (98 + 39 * n) (137 + 60 * n)
    (2689 + 2414 * n + 540 * n ^ 2) (2488 + 2153 * n + 465 * n ^ 2) (24208 + 21560 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_91 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (91 + 40 * n) (t * (((91 + 40 * n) - 1) * (3 * (91 + 40 * n) + 2))) := by
  refine family_refute' (91 + 40 * n) (11 + 5 * n) (42 + 18 * n) (139 + 62 * n) (3 + 1 * n) (92 + 39 * n) (139 + 60 * n)
    (2876 + 2492 * n + 540 * n ^ 2) (2606 + 2201 * n + 465 * n ^ 2) (24750 + 21800 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_92 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (92 + 40 * n) (t * (((92 + 40 * n) - 1) * (3 * (92 + 40 * n) + 2))) := by
  refine family_refute' (92 + 40 * n) (13 + 5 * n) (40 + 18 * n) (143 + 62 * n) (2 + 1 * n) (79 + 39 * n) (140 + 60 * n)
    (3187 + 2638 * n + 540 * n ^ 2) (2760 + 2287 * n + 465 * n ^ 2) (25298 + 22040 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_93 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (93 + 40 * n) (t * (((93 + 40 * n) - 1) * (3 * (93 + 40 * n) + 2))) := by
  refine family_refute' (93 + 40 * n) (12 + 5 * n) (42 + 18 * n) (143 + 62 * n) (3 + 1 * n) (88 + 39 * n) (142 + 60 * n)
    (3101 + 2590 * n + 540 * n ^ 2) (2758 + 2269 * n + 465 * n ^ 2) (25852 + 22280 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_94 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (94 + 40 * n) (t * (((94 + 40 * n) - 1) * (3 * (94 + 40 * n) + 2))) := by
  refine family_refute' (94 + 40 * n) (11 + 5 * n) (44 + 18 * n) (143 + 62 * n) (3 + 1 * n) (98 + 39 * n) (143 + 60 * n)
    (3014 + 2552 * n + 540 * n ^ 2) (2750 + 2261 * n + 465 * n ^ 2) (26412 + 22520 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_95 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (95 + 40 * n) (t * (((95 + 40 * n) - 1) * (3 * (95 + 40 * n) + 2))) := by
  refine family_refute' (95 + 40 * n) (13 + 5 * n) (41 + 18 * n) (148 + 62 * n) (3 + 1 * n) (83 + 39 * n) (145 + 60 * n)
    (3295 + 2678 * n + 540 * n ^ 2) (2872 + 2327 * n + 465 * n ^ 2) (26978 + 22760 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_96 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (96 + 40 * n) (t * (((96 + 40 * n) - 1) * (3 * (96 + 40 * n) + 2))) := by
  refine family_refute' (96 + 40 * n) (14 + 5 * n) (41 + 18 * n) (150 + 62 * n) (2 + 1 * n) (79 + 39 * n) (146 + 60 * n)
    (3510 + 2776 * n + 540 * n ^ 2) (3002 + 2395 * n + 465 * n ^ 2) (27550 + 23000 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_97 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (97 + 40 * n) (t * (((97 + 40 * n) - 1) * (3 * (97 + 40 * n) + 2))) := by
  refine family_refute' (97 + 40 * n) (11 + 5 * n) (46 + 18 * n) (147 + 62 * n) (3 + 1 * n) (104 + 39 * n) (148 + 60 * n)
    (3152 + 2612 * n + 540 * n ^ 2) (2894 + 2321 * n + 465 * n ^ 2) (28128 + 23240 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_98 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (98 + 40 * n) (t * (((98 + 40 * n) - 1) * (3 * (98 + 40 * n) + 2))) := by
  refine family_refute' (98 + 40 * n) (12 + 5 * n) (45 + 18 * n) (150 + 62 * n) (3 + 1 * n) (98 + 39 * n) (149 + 60 * n)
    (3351 + 2690 * n + 540 * n ^ 2) (3018 + 2369 * n + 465 * n ^ 2) (28712 + 23480 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_99 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (99 + 40 * n) (t * (((99 + 40 * n) - 1) * (3 * (99 + 40 * n) + 2))) := by
  refine family_refute' (99 + 40 * n) (14 + 5 * n) (43 + 18 * n) (154 + 62 * n) (2 + 1 * n) (85 + 39 * n) (151 + 60 * n)
    (3684 + 2836 * n + 540 * n ^ 2) (3182 + 2455 * n + 465 * n ^ 2) (29302 + 23720 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_100 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (100 + 40 * n) (t * (((100 + 40 * n) - 1) * (3 * (100 + 40 * n) + 2))) := by
  refine family_refute' (100 + 40 * n) (13 + 5 * n) (45 + 18 * n) (154 + 62 * n) (3 + 1 * n) (94 + 39 * n) (152 + 60 * n)
    (3592 + 2788 * n + 540 * n ^ 2) (3180 + 2437 * n + 465 * n ^ 2) (29898 + 23960 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_101 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (101 + 40 * n) (t * (((101 + 40 * n) - 1) * (3 * (101 + 40 * n) + 2))) := by
  refine family_refute' (101 + 40 * n) (12 + 5 * n) (47 + 18 * n) (154 + 62 * n) (3 + 1 * n) (104 + 39 * n) (154 + 60 * n)
    (3501 + 2750 * n + 540 * n ^ 2) (3174 + 2429 * n + 465 * n ^ 2) (30500 + 24200 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_102 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (102 + 40 * n) (t * (((102 + 40 * n) - 1) * (3 * (102 + 40 * n) + 2))) := by
  refine family_refute' (102 + 40 * n) (14 + 5 * n) (44 + 18 * n) (159 + 62 * n) (3 + 1 * n) (89 + 39 * n) (155 + 60 * n)
    (3800 + 2876 * n + 540 * n ^ 2) (3302 + 2495 * n + 465 * n ^ 2) (31108 + 24440 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_103 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (103 + 40 * n) (t * (((103 + 40 * n) - 1) * (3 * (103 + 40 * n) + 2))) := by
  refine family_refute' (103 + 40 * n) (15 + 5 * n) (44 + 18 * n) (161 + 62 * n) (2 + 1 * n) (85 + 39 * n) (157 + 60 * n)
    (4031 + 2974 * n + 540 * n ^ 2) (3442 + 2563 * n + 465 * n ^ 2) (31722 + 24680 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_104 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (104 + 40 * n) (t * (((104 + 40 * n) - 1) * (3 * (104 + 40 * n) + 2))) := by
  refine family_refute' (104 + 40 * n) (12 + 5 * n) (49 + 18 * n) (158 + 62 * n) (3 + 1 * n) (110 + 39 * n) (158 + 60 * n)
    (3651 + 2810 * n + 540 * n ^ 2) (3330 + 2489 * n + 465 * n ^ 2) (32342 + 24920 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem class_105 (n t : ℕ) (ht : 0 < t) :
    ¬ EvenConjAt (105 + 40 * n) (t * (((105 + 40 * n) - 1) * (3 * (105 + 40 * n) + 2))) := by
  refine family_refute' (105 + 40 * n) (13 + 5 * n) (48 + 18 * n) (161 + 62 * n) (3 + 1 * n) (104 + 39 * n) (160 + 60 * n)
    (3862 + 2888 * n + 540 * n ^ 2) (3460 + 2537 * n + 465 * n ^ 2) (32968 + 25160 * n + 4800 * n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  case refine_22 => push_cast; nlinarith [Int.natCast_nonneg n, pow_nonneg (Int.natCast_nonneg n) 2, pow_nonneg (Int.natCast_nonneg n) 3]
  all_goals first | omega | ring1 | nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]

theorem large (r t : ℕ) (hr : 66 ≤ r) (ht : 0 < t) :
    ¬ EvenConjAt r (t * ((r - 1) * (3 * r + 2))) := by
  obtain ⟨n, ρ, hρ, rfl⟩ : ∃ n ρ, ρ < 40 ∧ r = 66 + ρ + 40 * n :=
    ⟨(r - 66) / 40, (r - 66) % 40, by omega, by omega⟩
  interval_cases ρ
  · exact class_66 n t ht
  · exact class_67 n t ht
  · exact class_68 n t ht
  · exact class_69 n t ht
  · exact class_70 n t ht
  · exact class_71 n t ht
  · exact class_72 n t ht
  · exact class_73 n t ht
  · exact class_74 n t ht
  · exact class_75 n t ht
  · exact class_76 n t ht
  · exact class_77 n t ht
  · exact class_78 n t ht
  · exact class_79 n t ht
  · exact class_80 n t ht
  · exact class_81 n t ht
  · exact class_82 n t ht
  · exact class_83 n t ht
  · exact class_84 n t ht
  · exact class_85 n t ht
  · exact class_86 n t ht
  · exact class_87 n t ht
  · exact class_88 n t ht
  · exact class_89 n t ht
  · exact class_90 n t ht
  · exact class_91 n t ht
  · exact class_92 n t ht
  · exact class_93 n t ht
  · exact class_94 n t ht
  · exact class_95 n t ht
  · exact class_96 n t ht
  · exact class_97 n t ht
  · exact class_98 n t ht
  · exact class_99 n t ht
  · exact class_100 n t ht
  · exact class_101 n t ht
  · exact class_102 n t ht
  · exact class_103 n t ht
  · exact class_104 n t ht
  · exact class_105 n t ht
/-! ### r = 7, period 211 -/
def n7b2G : List ℕ :=
  [4, 9, 4, 4, 9, 4, 5, 8, 5, 5, 8, 5, 1, 9, 4, 3, 8, 5, 4, 7, 6, 4, 6, 7, 4, 5, 8, 4, 5, 8, 5, 5,
   8, 5, 4, 9, 4, 5, 8, 5, 5, 8, 5, 5, 8, 5, 1, 8, 5, 5, 6, 7, 1, 6, 7, 3, 5, 8, 5, 5, 8, 5, 5, 8,
   5, 5, 8, 5, 5, 8, 5, 5, 8, 5, 3, 8, 5, 3, 7, 6, 3, 6, 7, 3, 5, 8, 3, 5, 8, 5, 5, 8, 5, 5, 8, 5,
   5, 8, 5, 5, 8, 5, 5, 8, 5, 3, 7, 6, 1, 7, 6, 3, 5, 8, 2, 5, 8, 5, 5, 8, 5, 5, 8, 5, 4, 9, 4, 5,
   8, 5, 5, 8, 5, 4, 8, 5, 4, 7, 6, 4, 6, 7, 4, 5, 8, 3, 5, 8, 5, 4, 9, 4, 4, 9, 4, 5, 8, 5, 5, 8,
   5, 2, 9, 4, 4, 8, 5, 4, 7, 6, 4, 6, 7, 4, 5, 8, 4, 4, 9, 4, 5, 8, 5, 4, 9, 4, 4, 9, 4, 5, 8, 5,
   4, 9, 4, 4, 8, 5, 4, 7, 6, 4, 6, 7, 4, 5, 8, 4, 5, 8, 5]
def n7b2A2 : List ℕ :=
  [70, 214, 16, 50, 223, 28, 32, 223, 49, 14, 216, 73, 2, 203, 94, 3, 180, 116, 4, 157, 138, 4,
   135, 160, 4, 113, 182, 4, 91, 200, 10, 68, 212, 23, 46, 219, 36, 30, 216, 57, 15, 207, 80, 5,
   192, 103, 2, 173, 123, 5, 149, 147, 1, 129, 168, 3, 106, 189, 5, 83, 205, 14, 60, 214, 29, 39,
   216, 48, 22, 211, 70, 9, 199, 93, 3, 181, 115, 3, 159, 137, 3, 137, 159, 3, 115, 181, 3, 93,
   199, 9, 70, 211, 22, 48, 216, 39, 29, 214, 60, 14, 205, 83, 5, 189, 106, 3, 168, 129, 1, 147,
   149, 5, 124, 172, 2, 103, 192, 5, 80, 207, 15, 57, 216, 30, 36, 219, 46, 23, 212, 68, 10, 200,
   91, 4, 182, 113, 4, 160, 135, 4, 138, 157, 4, 116, 180, 3, 94, 198, 9, 71, 214, 15, 51, 223,
   27, 33, 223, 48, 15, 216, 72, 3, 203, 93, 4, 180, 115, 4, 158, 137, 4, 136, 159, 4, 114, 181,
   4, 92, 203, 4, 70, 216, 17, 47, 224, 30, 30, 224, 47, 17, 216, 70, 4, 203, 92, 4, 181, 114, 4,
   159, 136, 4, 137, 158, 4, 115, 180, 4, 93, 198, 10]
def n7b2Q2 : List ℕ :=
  [18, 24, 4, 13, 25, 7, 7, 28, 10, 3, 27, 15, 2, 23, 24, 1, 23, 24, 1, 23, 23, 1, 23, 23, 1, 23,
   23, 1, 19, 25, 2, 14, 27, 5, 12, 25, 9, 6, 27, 12, 3, 26, 16, 1, 24, 21, 2, 22, 25, 1, 25, 21,
   1, 22, 24, 1, 22, 24, 1, 17, 26, 3, 12, 27, 6, 8, 27, 10, 5, 27, 14, 2, 25, 19, 1, 23, 23, 1,
   23, 23, 1, 23, 23, 1, 23, 23, 1, 19, 25, 2, 14, 27, 5, 10, 27, 8, 6, 27, 12, 3, 26, 17, 1, 24,
   22, 1, 24, 22, 1, 21, 25, 2, 25, 22, 1, 21, 24, 1, 16, 26, 3, 12, 27, 6, 9, 25, 12, 5, 27, 14,
   2, 25, 19, 1, 23, 23, 1, 23, 23, 1, 23, 23, 1, 24, 23, 1, 19, 25, 2, 18, 24, 4, 13, 25, 7, 7,
   28, 10, 3, 27, 15, 2, 23, 24, 1, 23, 23, 1, 23, 23, 1, 23, 23, 1, 23, 23, 1, 23, 23, 1, 14, 27,
   4, 12, 25, 8, 8, 25, 12, 4, 27, 14, 1, 23, 23, 1, 23, 23, 1, 23, 23, 1, 23, 23, 1, 23, 23, 1,
   19, 25, 2]
theorem n7b2_2 : Row (2 * 7 - 1) 211 (2 * ((7 - 1) * (3 * 7 + 2))) n7b2G n7b2A2 n7b2Q2 := by
  decide +kernel
theorem n7b2_s2 : 2 * (∑ i ∈ range 211, per 211 n7b2A2 i) + 1 ≤ (2 * 7 ^ 2 - 1) * 211 * 2 := by
  decide +kernel

theorem case_n7b2 : ¬ EvenConjAt 7 (2 * ((7 - 1) * (3 * 7 + 2))) := by
  simpa using finish 7 211 2 2 (by norm_num) (by norm_num) (by norm_num) n7b2_2 n7b2_2
    (Nat.le_of_succ_le n7b2_s2) n7b2_s2 0

/-! ### r = 7, period 28 -/
def n7b3G : List ℕ :=
  [8, 5, 5, 8, 5, 6, 7, 6, 5, 8, 5, 6, 7, 6, 7, 6, 7, 6, 5, 8, 5, 6, 7, 6, 5, 8, 5, 5]
def n7b3A3 : List ℕ :=
  [315, 70, 43, 310, 100, 24, 294, 138, 5, 272, 171, 6, 238, 204, 7, 204, 238, 6, 171, 272, 5,
   138, 294, 24, 100, 310, 43, 70]
def n7b3Q3 : List ℕ :=
  [40, 14, 9, 39, 20, 4, 42, 23, 1, 34, 35, 1, 34, 34, 1, 34, 34, 1, 35, 34, 1, 23, 42, 4, 20, 39,
   9, 14]
theorem n7b3_3 : Row (2 * 7 - 1) 28 (3 * ((7 - 1) * (3 * 7 + 2))) n7b3G n7b3A3 n7b3Q3 := by
  decide +kernel
theorem n7b3_s3 : 2 * (∑ i ∈ range 28, per 28 n7b3A3 i) + 1 ≤ (2 * 7 ^ 2 - 1) * 28 * 3 := by
  decide +kernel
def n7b3A4 : List ℕ :=
  [416, 95, 60, 409, 135, 35, 388, 185, 10, 359, 228, 11, 315, 271, 12, 271, 315, 11, 228, 359,
   10, 185, 388, 35, 135, 409, 60, 95]
def n7b3Q4 : List ℕ :=
  [52, 19, 12, 52, 27, 6, 56, 31, 2, 45, 46, 2, 45, 46, 2, 46, 45, 2, 46, 45, 2, 31, 56, 6, 27,
   52, 12, 19]
theorem n7b3_4 : Row (2 * 7 - 1) 28 (4 * ((7 - 1) * (3 * 7 + 2))) n7b3G n7b3A4 n7b3Q4 := by
  decide +kernel
theorem n7b3_s4 : 2 * (∑ i ∈ range 28, per 28 n7b3A4 i) + 1 ≤ (2 * 7 ^ 2 - 1) * 28 * 4 := by
  decide +kernel
def n7b3A5 : List ℕ :=
  [529, 114, 70, 520, 165, 38, 494, 230, 5, 456, 286, 6, 399, 342, 7, 342, 399, 6, 286, 456, 5,
   230, 494, 38, 165, 520, 70, 114]
def n7b3Q5 : List ℕ :=
  [67, 23, 14, 65, 33, 7, 71, 39, 1, 57, 58, 1, 57, 57, 1, 57, 57, 1, 58, 57, 1, 39, 71, 7, 33,
   65, 14, 23]
theorem n7b3_5 : Row (2 * 7 - 1) 28 (5 * ((7 - 1) * (3 * 7 + 2))) n7b3G n7b3A5 n7b3Q5 := by
  decide +kernel
theorem n7b3_s5 : 2 * (∑ i ∈ range 28, per 28 n7b3A5 i) + 1 ≤ (2 * 7 ^ 2 - 1) * 28 * 5 := by
  decide +kernel

theorem case_n7b3 (t : ℕ) (ht : 3 ≤ t) : ¬ EvenConjAt 7 (t * ((7 - 1) * (3 * 7 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 3 + 3 ∨ t = c * 3 + 4 ∨ t = c * 3 + 5 :=
    ⟨t / 3 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl
  · exact finish 7 28 3 3 (by norm_num) (by norm_num) (by norm_num) n7b3_3 n7b3_3
      (Nat.le_of_succ_le n7b3_s3) n7b3_s3 c
  · exact finish 7 28 3 4 (by norm_num) (by norm_num) (by norm_num) n7b3_3 n7b3_4
      (Nat.le_of_succ_le n7b3_s3) n7b3_s4 c
  · exact finish 7 28 3 5 (by norm_num) (by norm_num) (by norm_num) n7b3_3 n7b3_5
      (Nat.le_of_succ_le n7b3_s3) n7b3_s5 c

/-! ### r = 8, period 34 -/
def n8b2G : List ℕ :=
  [6, 9, 6, 6, 9, 6, 5, 10, 5, 6, 9, 6, 5, 10, 5, 6, 9, 6, 6, 9, 6, 5, 9, 6, 5, 8, 7, 5, 7, 8, 5,
   6, 9, 5]
def n8b2A2 : List ℕ :=
  [130, 251, 11, 104, 267, 23, 78, 279, 35, 57, 282, 57, 35, 279, 78, 23, 267, 104, 11, 251, 130,
   5, 230, 155, 5, 205, 180, 5, 180, 205, 5, 155, 230, 5]
def n8b2Q2 : List ℕ :=
  [22, 28, 2, 18, 30, 4, 16, 28, 7, 10, 32, 10, 7, 28, 16, 4, 30, 18, 2, 28, 22, 1, 26, 26, 1, 26,
   26, 1, 26, 26, 1, 26, 26, 1]
theorem n8b2_2 : Row (2 * 8 - 1) 34 (2 * ((8 - 1) * (3 * 8 + 2))) n8b2G n8b2A2 n8b2Q2 := by
  decide +kernel
theorem n8b2_s2 : 2 * (∑ i ∈ range 34, per 34 n8b2A2 i) + 1 ≤ (2 * 8 ^ 2 - 1) * 34 * 2 := by
  decide +kernel
def n8b2A3 : List ℕ :=
  [196, 378, 15, 156, 401, 34, 117, 419, 52, 86, 423, 84, 53, 420, 115, 34, 403, 154, 15, 380,
   194, 5, 348, 232, 5, 310, 270, 5, 272, 308, 5, 234, 346, 5]
def n8b2Q3 : List ℕ :=
  [33, 42, 3, 26, 45, 6, 24, 42, 11, 15, 47, 14, 11, 42, 23, 6, 45, 26, 3, 43, 33, 1, 39, 39, 1,
   39, 39, 1, 39, 39, 1, 39, 39, 1]
theorem n8b2_3 : Row (2 * 8 - 1) 34 (3 * ((8 - 1) * (3 * 8 + 2))) n8b2G n8b2A3 n8b2Q3 := by
  decide +kernel
theorem n8b2_s3 : 2 * (∑ i ∈ range 34, per 34 n8b2A3 i) + 1 ≤ (2 * 8 ^ 2 - 1) * 34 * 3 := by
  decide +kernel

theorem case_n8b2 (t : ℕ) (ht : 2 ≤ t) : ¬ EvenConjAt 8 (t * ((8 - 1) * (3 * 8 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 2 + 2 ∨ t = c * 2 + 3 :=
    ⟨t / 2 - 1, by omega⟩
  rcases hc with rfl | rfl
  · exact finish 8 34 2 2 (by norm_num) (by norm_num) (by norm_num) n8b2_2 n8b2_2
      (Nat.le_of_succ_le n8b2_s2) n8b2_s2 c
  · exact finish 8 34 2 3 (by norm_num) (by norm_num) (by norm_num) n8b2_2 n8b2_3
      (Nat.le_of_succ_le n8b2_s2) n8b2_s3 c

/-! ### r = 9, period 40 -/
def n9b2G : List ℕ :=
  [5, 12, 5, 6, 11, 6, 6, 11, 6, 6, 11, 6, 6, 10, 7, 5, 10, 7, 5, 9, 8, 5, 8, 9, 5, 7, 10, 5, 7,
   10, 6, 6, 11, 6, 6, 11, 6, 6, 11, 6]
def n9b2A2 : List ℕ :=
  [65, 365, 65, 47, 360, 90, 29, 350, 117, 17, 333, 145, 11, 310, 174, 5, 286, 202, 5, 258, 230,
   5, 230, 258, 5, 202, 286, 5, 174, 310, 11, 145, 333, 17, 117, 350, 29, 90, 360, 47]
def n9b2Q2 : List ℕ :=
  [13, 31, 13, 8, 33, 15, 5, 32, 20, 3, 31, 25, 2, 31, 25, 1, 29, 29, 1, 29, 29, 1, 29, 29, 1, 29,
   29, 1, 25, 31, 2, 25, 31, 3, 20, 32, 5, 15, 33, 8]
theorem n9b2_2 : Row (2 * 9 - 1) 40 (2 * ((9 - 1) * (3 * 9 + 2))) n9b2G n9b2A2 n9b2Q2 := by
  decide +kernel
theorem n9b2_s2 : 2 * (∑ i ∈ range 40, per 40 n9b2A2 i) + 1 ≤ (2 * 9 ^ 2 - 1) * 40 * 2 := by
  decide +kernel
def n9b2A3 : List ℕ :=
  [96, 551, 95, 69, 544, 133, 42, 528, 174, 23, 503, 216, 13, 470, 260, 5, 432, 303, 5, 389, 346,
   5, 346, 389, 5, 303, 432, 5, 260, 469, 14, 216, 503, 23, 174, 528, 42, 134, 543, 69]
def n9b2Q3 : List ℕ :=
  [20, 46, 19, 12, 50, 23, 7, 48, 29, 4, 46, 36, 3, 47, 38, 1, 44, 44, 1, 44, 44, 1, 44, 44, 1,
   44, 44, 1, 38, 47, 3, 36, 46, 4, 29, 48, 7, 23, 50, 12]
theorem n9b2_3 : Row (2 * 9 - 1) 40 (3 * ((9 - 1) * (3 * 9 + 2))) n9b2G n9b2A3 n9b2Q3 := by
  decide +kernel
theorem n9b2_s3 : 2 * (∑ i ∈ range 40, per 40 n9b2A3 i) + 1 ≤ (2 * 9 ^ 2 - 1) * 40 * 3 := by
  decide +kernel

theorem case_n9b2 (t : ℕ) (ht : 2 ≤ t) : ¬ EvenConjAt 9 (t * ((9 - 1) * (3 * 9 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 2 + 2 ∨ t = c * 2 + 3 :=
    ⟨t / 2 - 1, by omega⟩
  rcases hc with rfl | rfl
  · exact finish 9 40 2 2 (by norm_num) (by norm_num) (by norm_num) n9b2_2 n9b2_2
      (Nat.le_of_succ_le n9b2_s2) n9b2_s2 c
  · exact finish 9 40 2 3 (by norm_num) (by norm_num) (by norm_num) n9b2_2 n9b2_3
      (Nat.le_of_succ_le n9b2_s2) n9b2_s3 c

/-! ### r = 10, period 46 -/
def n10b2G : List ℕ :=
  [12, 7, 6, 13, 6, 6, 13, 6, 2, 14, 5, 3, 13, 6, 4, 12, 7, 4, 11, 8, 4, 11, 8, 11, 8, 11, 4, 8,
   11, 4, 7, 12, 4, 6, 13, 3, 5, 14, 2, 6, 13, 6, 6, 13, 6, 7]
def n10b2A2 : List ℕ :=
  [483, 67, 36, 479, 98, 16, 465, 131, 2, 444, 162, 3, 412, 193, 4, 380, 224, 4, 349, 255, 4, 318,
   283, 11, 283, 318, 4, 255, 349, 4, 224, 380, 4, 193, 412, 3, 162, 444, 2, 131, 465, 16, 98,
   479, 36, 67]
def n10b2Q2 : List ℕ :=
  [41, 10, 6, 37, 17, 3, 36, 22, 1, 32, 33, 1, 32, 33, 1, 32, 32, 1, 32, 32, 1, 29, 36, 1, 36, 29,
   1, 32, 32, 1, 32, 32, 1, 33, 32, 1, 33, 32, 1, 22, 36, 3, 17, 37, 6, 10]
theorem n10b2_2 : Row (2 * 10 - 1) 46 (2 * ((10 - 1) * (3 * 10 + 2))) n10b2G n10b2A2 n10b2Q2 := by
  decide +kernel
theorem n10b2_s2 : 2 * (∑ i ∈ range 46, per 46 n10b2A2 i) + 1 ≤ (2 * 10 ^ 2 - 1) * 46 * 2 := by
  decide +kernel
def n10b2A3 : List ℕ :=
  [727, 99, 54, 721, 145, 23, 700, 195, 2, 668, 242, 3, 620, 289, 4, 572, 336, 4, 525, 383, 4,
   478, 426, 14, 426, 478, 4, 383, 525, 4, 336, 572, 4, 289, 620, 3, 242, 668, 2, 195, 700, 23,
   145, 721, 54, 99]
def n10b2Q3 : List ℕ :=
  [61, 15, 9, 56, 25, 4, 54, 33, 1, 48, 49, 1, 48, 49, 1, 48, 48, 1, 48, 48, 1, 44, 54, 2, 54, 44,
   1, 48, 48, 1, 48, 48, 1, 49, 48, 1, 49, 48, 1, 33, 54, 4, 25, 56, 9, 15]
theorem n10b2_3 : Row (2 * 10 - 1) 46 (3 * ((10 - 1) * (3 * 10 + 2))) n10b2G n10b2A3 n10b2Q3 := by
  decide +kernel
theorem n10b2_s3 : 2 * (∑ i ∈ range 46, per 46 n10b2A3 i) + 1 ≤ (2 * 10 ^ 2 - 1) * 46 * 3 := by
  decide +kernel

theorem case_n10b2 (t : ℕ) (ht : 2 ≤ t) : ¬ EvenConjAt 10 (t * ((10 - 1) * (3 * 10 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 2 + 2 ∨ t = c * 2 + 3 :=
    ⟨t / 2 - 1, by omega⟩
  rcases hc with rfl | rfl
  · exact finish 10 46 2 2 (by norm_num) (by norm_num) (by norm_num) n10b2_2 n10b2_2
      (Nat.le_of_succ_le n10b2_s2) n10b2_s2 c
  · exact finish 10 46 2 3 (by norm_num) (by norm_num) (by norm_num) n10b2_2 n10b2_3
      (Nat.le_of_succ_le n10b2_s2) n10b2_s3 c

/-! ### r = 11, period 52 -/
def n11b2G : List ℕ :=
  [15, 6, 6, 15, 6, 6, 14, 7, 5, 15, 6, 3, 15, 6, 4, 14, 7, 5, 13, 8, 5, 12, 9, 5, 11, 10, 5, 10,
   11, 5, 9, 12, 5, 8, 13, 5, 7, 14, 4, 6, 15, 3, 6, 15, 5, 7, 14, 6, 6, 15, 6, 6]
def n11b2A2 : List ℕ :=
  [585, 77, 51, 581, 107, 30, 568, 143, 10, 549, 178, 3, 520, 212, 4, 485, 246, 5, 450, 280, 5,
   416, 314, 5, 382, 348, 5, 348, 382, 5, 314, 416, 5, 280, 450, 5, 246, 485, 4, 212, 520, 3, 178,
   549, 10, 143, 568, 30, 107, 581, 51, 77]
def n11b2Q2 : List ℕ :=
  [39, 13, 9, 39, 18, 5, 41, 21, 2, 37, 30, 1, 35, 36, 1, 35, 36, 1, 35, 35, 1, 35, 35, 1, 35, 35,
   1, 35, 35, 1, 35, 35, 1, 35, 35, 1, 36, 35, 1, 36, 35, 1, 30, 37, 2, 21, 41, 5, 18, 39, 9, 13]
theorem n11b2_2 : Row (2 * 11 - 1) 52 (2 * ((11 - 1) * (3 * 11 + 2))) n11b2G n11b2A2 n11b2Q2 := by
  decide +kernel
theorem n11b2_s2 : 2 * (∑ i ∈ range 52, per 52 n11b2A2 i) + 1 ≤ (2 * 11 ^ 2 - 1) * 52 * 2 := by
  decide +kernel
def n11b2A3 : List ℕ :=
  [879, 116, 75, 872, 162, 43, 853, 215, 13, 825, 267, 3, 781, 319, 4, 728, 370, 5, 676, 421, 8,
   623, 471, 9, 572, 521, 10, 521, 572, 9, 471, 623, 8, 421, 676, 5, 370, 728, 4, 319, 781, 3,
   267, 825, 13, 215, 853, 43, 162, 872, 75, 116]
def n11b2Q3 : List ℕ :=
  [59, 20, 13, 59, 27, 8, 61, 31, 3, 55, 45, 1, 53, 54, 1, 52, 53, 1, 52, 53, 2, 52, 53, 2, 52,
   53, 2, 53, 52, 2, 53, 52, 2, 53, 52, 1, 53, 52, 1, 54, 53, 1, 45, 55, 3, 31, 61, 8, 27, 59, 13,
   20]
theorem n11b2_3 : Row (2 * 11 - 1) 52 (3 * ((11 - 1) * (3 * 11 + 2))) n11b2G n11b2A3 n11b2Q3 := by
  decide +kernel
theorem n11b2_s3 : 2 * (∑ i ∈ range 52, per 52 n11b2A3 i) + 1 ≤ (2 * 11 ^ 2 - 1) * 52 * 3 := by
  decide +kernel

theorem case_n11b2 (t : ℕ) (ht : 2 ≤ t) : ¬ EvenConjAt 11 (t * ((11 - 1) * (3 * 11 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 2 + 2 ∨ t = c * 2 + 3 :=
    ⟨t / 2 - 1, by omega⟩
  rcases hc with rfl | rfl
  · exact finish 11 52 2 2 (by norm_num) (by norm_num) (by norm_num) n11b2_2 n11b2_2
      (Nat.le_of_succ_le n11b2_s2) n11b2_s2 c
  · exact finish 11 52 2 3 (by norm_num) (by norm_num) (by norm_num) n11b2_2 n11b2_3
      (Nat.le_of_succ_le n11b2_s2) n11b2_s3 c

/-! ### r = 12, period 55 -/
def n12b1G : List ℕ :=
  [14, 9, 1, 14, 9, 2, 13, 10, 3, 12, 11, 3, 11, 12, 3, 10, 13, 3, 9, 14, 3, 9, 14, 6, 8, 15, 5,
   8, 15, 8, 7, 16, 7, 8, 15, 7, 8, 15, 8, 8, 15, 8, 7, 15, 8, 7, 16, 7, 8, 14, 9, 6, 15, 8, 3]
def n12b1A1 : List ℕ :=
  [280, 155, 1, 263, 173, 2, 244, 191, 3, 225, 209, 3, 207, 227, 3, 189, 245, 3, 171, 263, 3, 153,
   279, 6, 134, 295, 9, 116, 308, 15, 97, 320, 21, 80, 327, 33, 63, 330, 47, 47, 330, 63, 33, 327,
   80, 21, 320, 97, 15, 308, 117, 6, 296, 136, 3]
def n12b1Q1 : List ℕ :=
  [20, 18, 1, 19, 20, 1, 19, 20, 1, 19, 19, 1, 19, 19, 1, 19, 19, 1, 19, 19, 1, 17, 20, 1, 17, 20,
   2, 15, 21, 2, 14, 20, 3, 10, 22, 5, 8, 22, 6, 6, 22, 8, 5, 22, 10, 3, 20, 14, 2, 22, 13, 1, 20,
   17, 1]
theorem n12b1_1 : Row (2 * 12 - 1) 55 (1 * ((12 - 1) * (3 * 12 + 2))) n12b1G n12b1A1 n12b1Q1 := by
  decide +kernel
theorem n12b1_s1 : 2 * (∑ i ∈ range 55, per 55 n12b1A1 i) + 1 ≤ (2 * 12 ^ 2 - 1) * 55 * 1 := by
  decide +kernel

theorem case_n12b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 12 (t * ((12 - 1) * (3 * 12 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 12 55 1 1 (by norm_num) (by norm_num) (by norm_num) n12b1_1 n12b1_1
      (Nat.le_of_succ_le n12b1_s1) n12b1_s1 c

/-! ### r = 13, period 119 -/
def n13b1G : List ℕ :=
  [7, 18, 7, 9, 16, 8, 9, 16, 9, 9, 16, 9, 7, 18, 7, 8, 17, 8, 9, 16, 9, 9, 16, 9, 8, 16, 9, 8,
   17, 8, 6, 17, 8, 8, 15, 10, 6, 13, 12, 1, 14, 11, 2, 13, 12, 3, 12, 13, 4, 11, 14, 5, 10, 15,
   6, 9, 16, 7, 8, 17, 8, 9, 16, 8, 8, 17, 8, 9, 16, 9, 8, 17, 8, 8, 17, 8, 8, 17, 8, 9, 16, 9, 8,
   17, 8, 8, 16, 9, 8, 17, 8, 7, 16, 9, 6, 15, 10, 5, 14, 11, 4, 13, 12, 3, 12, 13, 2, 13, 12, 7,
   10, 15, 6, 10, 15, 7, 9, 16, 9]
def n13b1A1 : List ℕ :=
  [151, 354, 7, 132, 368, 15, 111, 379, 26, 90, 386, 41, 70, 391, 53, 56, 390, 69, 42, 386, 89,
   27, 379, 110, 16, 368, 131, 8, 354, 151, 6, 336, 170, 8, 315, 190, 6, 297, 212, 1, 280, 231, 2,
   260, 250, 3, 240, 269, 4, 220, 288, 5, 200, 307, 6, 180, 326, 7, 160, 345, 8, 140, 360, 15,
   119, 373, 22, 100, 382, 34, 80, 388, 47, 63, 390, 62, 48, 388, 79, 35, 382, 99, 22, 374, 118,
   15, 361, 139, 8, 346, 159, 7, 327, 179, 6, 308, 199, 5, 289, 219, 4, 270, 239, 3, 251, 259, 2,
   232, 276, 7, 210, 296, 6, 191, 315, 7, 171, 333, 9]
def n13b1Q1 : List ℕ :=
  [22, 20, 1, 15, 23, 2, 13, 24, 3, 10, 25, 5, 10, 22, 8, 7, 23, 9, 5, 25, 10, 3, 24, 13, 2, 23,
   15, 1, 21, 19, 1, 20, 22, 1, 21, 19, 1, 23, 18, 1, 20, 21, 1, 20, 21, 1, 20, 21, 1, 20, 21, 1,
   20, 21, 1, 20, 21, 1, 20, 21, 1, 16, 23, 2, 15, 22, 3, 12, 24, 4, 10, 23, 6, 8, 23, 8, 6, 23,
   10, 4, 24, 11, 3, 22, 15, 2, 23, 16, 1, 21, 20, 1, 21, 20, 1, 21, 20, 1, 21, 20, 1, 21, 20, 1,
   21, 20, 1, 18, 23, 1, 21, 20, 1, 20, 21, 1, 19, 21, 1]
theorem n13b1_1 : Row (2 * 13 - 1) 119 (1 * ((13 - 1) * (3 * 13 + 2))) n13b1G n13b1A1 n13b1Q1 := by
  decide +kernel
theorem n13b1_s1 : 2 * (∑ i ∈ range 119, per 119 n13b1A1 i) + 1 ≤ (2 * 13 ^ 2 - 1) * 119 * 1 := by
  decide +kernel

theorem case_n13b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 13 (t * ((13 - 1) * (3 * 13 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 13 119 1 1 (by norm_num) (by norm_num) (by norm_num) n13b1_1 n13b1_1
      (Nat.le_of_succ_le n13b1_s1) n13b1_s1 c

/-! ### r = 14, period 253 -/
def n14b1G : List ℕ :=
  [13, 14, 9, 14, 13, 11, 12, 15, 9, 10, 17, 4, 10, 17, 3, 10, 17, 5, 10, 17, 10, 10, 17, 9, 9,
   18, 9, 10, 17, 10, 9, 18, 9, 9, 18, 9, 9, 18, 9, 10, 17, 10, 8, 19, 8, 9, 17, 10, 8, 18, 9, 11,
   16, 11, 4, 18, 9, 7, 16, 11, 7, 15, 12, 7, 13, 14, 3, 13, 14, 2, 13, 14, 4, 12, 15, 6, 12, 15,
   11, 11, 16, 8, 9, 18, 9, 9, 18, 8, 10, 17, 9, 10, 17, 10, 9, 18, 9, 10, 17, 10, 9, 18, 9, 10,
   17, 10, 9, 17, 10, 8, 18, 9, 9, 18, 9, 8, 16, 11, 11, 15, 12, 6, 15, 12, 4, 14, 13, 2, 14, 13,
   3, 14, 13, 7, 12, 15, 7, 11, 16, 7, 9, 18, 4, 11, 16, 11, 9, 18, 8, 10, 17, 9, 8, 19, 8, 10,
   17, 10, 9, 18, 9, 9, 18, 9, 9, 18, 9, 10, 17, 10, 9, 18, 9, 9, 16, 11, 7, 19, 8, 9, 18, 9, 11,
   16, 11, 9, 16, 11, 11, 15, 12, 13, 13, 14, 11, 13, 14, 13, 11, 16, 11, 10, 17, 9, 10, 17, 10,
   9, 18, 6, 9, 18, 8, 10, 17, 9, 8, 19, 8, 9, 18, 9, 11, 16, 11, 11, 16, 11, 9, 18, 9, 8, 19, 8,
   9, 17, 10, 8, 18, 9, 6, 18, 9, 10, 17, 10, 9, 17, 10, 11, 16, 11, 13]
def n14b1A1 : List ℕ :=
  [310, 273, 9, 291, 293, 11, 269, 315, 9, 249, 339, 4, 230, 361, 3, 209, 381, 5, 187, 399, 10,
   164, 415, 18, 141, 429, 26, 120, 438, 40, 98, 445, 54, 79, 448, 70, 62, 447, 88, 47, 442, 109,
   32, 435, 128, 25, 422, 150, 15, 409, 171, 11, 391, 195, 4, 374, 215, 7, 351, 236, 7, 330, 257,
   7, 309, 280, 3, 290, 302, 2, 269, 322, 4, 247, 342, 6, 225, 360, 11, 202, 378, 16, 180, 396,
   18, 160, 412, 23, 140, 423, 34, 119, 431, 48, 98, 437, 62, 80, 438, 80, 62, 437, 98, 48, 431,
   119, 34, 423, 140, 23, 412, 160, 18, 396, 180, 16, 378, 202, 11, 360, 225, 6, 342, 247, 4, 322,
   269, 2, 302, 290, 3, 280, 309, 7, 257, 330, 7, 236, 351, 7, 215, 374, 4, 195, 391, 11, 171,
   409, 15, 150, 422, 25, 128, 435, 32, 109, 442, 47, 88, 447, 62, 70, 448, 79, 54, 445, 98, 40,
   438, 120, 26, 429, 141, 18, 415, 165, 7, 401, 186, 9, 378, 206, 11, 356, 228, 9, 336, 248, 11,
   314, 268, 13, 292, 290, 11, 272, 310, 13, 250, 332, 11, 230, 354, 9, 210, 374, 10, 189, 394,
   11, 169, 411, 15, 148, 424, 25, 126, 437, 32, 107, 445, 45, 87, 448, 65, 65, 448, 87, 45, 445,
   107, 32, 437, 126, 25, 424, 148, 15, 411, 169, 11, 394, 189, 10, 374, 210, 9, 354, 230, 11,
   332, 250, 13]
def n14b1Q1 : List ℕ :=
  [24, 20, 1, 21, 23, 1, 23, 21, 1, 25, 20, 1, 23, 22, 1, 21, 23, 1, 19, 24, 1, 17, 25, 2, 16, 24,
   3, 12, 26, 4, 11, 25, 6, 9, 25, 8, 7, 25, 10, 5, 26, 11, 4, 23, 16, 3, 25, 15, 2, 23, 19, 1,
   25, 18, 1, 21, 24, 1, 22, 22, 1, 22, 22, 1, 24, 20, 1, 23, 22, 1, 21, 23, 1, 21, 23, 1, 19, 24,
   1, 19, 24, 2, 20, 22, 2, 18, 23, 3, 14, 25, 4, 12, 26, 5, 11, 25, 7, 8, 26, 8, 7, 25, 11, 5,
   26, 12, 4, 25, 14, 3, 23, 18, 2, 22, 20, 2, 24, 19, 1, 24, 19, 1, 23, 21, 1, 23, 21, 1, 22, 23,
   1, 20, 24, 1, 22, 22, 1, 22, 22, 1, 24, 21, 1, 18, 25, 1, 19, 23, 2, 15, 25, 3, 16, 23, 4, 11,
   26, 5, 10, 25, 7, 8, 25, 9, 6, 25, 11, 4, 26, 12, 3, 24, 16, 2, 26, 15, 1, 22, 24, 1, 21, 23,
   1, 23, 21, 1, 21, 23, 1, 21, 23, 1, 23, 21, 1, 21, 23, 1, 23, 21, 1, 23, 21, 1, 21, 22, 1, 21,
   22, 2, 19, 23, 2, 15, 25, 3, 16, 23, 4, 12, 25, 5, 8, 28, 6, 6, 28, 8, 5, 25, 12, 4, 23, 16, 3,
   25, 15, 2, 23, 19, 2, 22, 21, 1, 22, 21, 1, 21, 23, 1, 21, 23, 1]
theorem n14b1_1 : Row (2 * 14 - 1) 253 (1 * ((14 - 1) * (3 * 14 + 2))) n14b1G n14b1A1 n14b1Q1 := by
  decide +kernel
theorem n14b1_s1 : 2 * (∑ i ∈ range 253, per 253 n14b1A1 i) + 1 ≤ (2 * 14 ^ 2 - 1) * 253 * 1 := by
  decide +kernel

theorem case_n14b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 14 (t * ((14 - 1) * (3 * 14 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 14 253 1 1 (by norm_num) (by norm_num) (by norm_num) n14b1_1 n14b1_1
      (Nat.le_of_succ_le n14b1_s1) n14b1_s1 c

/-! ### r = 15, period 70 -/
def n15b1G : List ℕ :=
  [18, 11, 9, 20, 9, 9, 19, 10, 10, 19, 10, 7, 22, 7, 8, 21, 8, 9, 20, 9, 10, 19, 10, 11, 18, 11,
   12, 17, 12, 13, 16, 13, 14, 15, 14, 15, 14, 15, 14, 13, 16, 13, 12, 17, 12, 11, 18, 11, 10, 19,
   10, 9, 20, 9, 8, 21, 8, 7, 22, 7, 10, 19, 10, 10, 19, 9, 9, 20, 9, 11]
def n15b1A1 : List ℕ :=
  [538, 75, 52, 537, 96, 36, 530, 120, 20, 520, 146, 7, 506, 168, 8, 483, 190, 9, 460, 212, 10,
   437, 234, 11, 414, 256, 12, 391, 278, 13, 368, 300, 14, 345, 322, 15, 322, 345, 14, 300, 368,
   13, 278, 391, 12, 256, 414, 11, 234, 437, 10, 212, 460, 9, 190, 483, 8, 168, 506, 7, 146, 520,
   20, 120, 530, 36, 96, 537, 52, 75]
def n15b1Q1 : List ℕ :=
  [30, 7, 6, 27, 11, 4, 28, 12, 2, 28, 15, 1, 23, 24, 1, 23, 24, 1, 23, 24, 1, 23, 24, 1, 23, 24,
   1, 23, 24, 1, 23, 24, 1, 23, 23, 1, 23, 23, 1, 24, 23, 1, 24, 23, 1, 24, 23, 1, 24, 23, 1, 24,
   23, 1, 24, 23, 1, 24, 23, 1, 15, 28, 2, 12, 28, 4, 11, 27, 6, 7]
theorem n15b1_1 : Row (2 * 15 - 1) 70 (1 * ((15 - 1) * (3 * 15 + 2))) n15b1G n15b1A1 n15b1Q1 := by
  decide +kernel
theorem n15b1_s1 : 2 * (∑ i ∈ range 70, per 70 n15b1A1 i) + 1 ≤ (2 * 15 ^ 2 - 1) * 70 * 1 := by
  decide +kernel

theorem case_n15b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 15 (t * ((15 - 1) * (3 * 15 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 15 70 1 1 (by norm_num) (by norm_num) (by norm_num) n15b1_1 n15b1_1
      (Nat.le_of_succ_le n15b1_s1) n15b1_s1 c

/-! ### r = 16, period 73 -/
def n16b1G : List ℕ :=
  [19, 12, 9, 19, 12, 6, 19, 12, 6, 18, 13, 6, 17, 14, 6, 16, 15, 6, 15, 16, 6, 14, 17, 6, 13, 18,
   6, 13, 18, 8, 12, 19, 11, 11, 20, 7, 12, 19, 12, 11, 20, 11, 11, 20, 11, 9, 22, 9, 11, 20, 10,
   10, 21, 9, 11, 20, 11, 11, 20, 11, 12, 19, 12, 10, 21, 10, 10, 21, 10, 12, 19, 12, 8]
def n16b1A1 : List ℕ :=
  [511, 251, 9, 491, 276, 6, 469, 300, 6, 445, 324, 6, 421, 348, 6, 397, 372, 6, 373, 396, 6, 349,
   420, 6, 325, 444, 6, 301, 467, 8, 276, 489, 11, 251, 511, 14, 227, 528, 23, 201, 545, 32, 176,
   558, 44, 152, 571, 53, 132, 577, 70, 110, 581, 87, 92, 580, 107, 73, 577, 129, 56, 570, 154,
   39, 561, 177, 30, 546, 200, 24, 528, 226, 15]
def n16b1Q1 : List ℕ :=
  [27, 21, 1, 26, 23, 1, 25, 25, 1, 25, 25, 1, 25, 25, 1, 25, 25, 1, 25, 25, 1, 25, 25, 1, 25, 25,
   1, 24, 26, 1, 23, 26, 1, 23, 26, 2, 19, 28, 2, 19, 28, 3, 16, 28, 4, 17, 26, 6, 12, 29, 7, 11,
   28, 10, 9, 29, 10, 7, 29, 12, 5, 30, 13, 4, 27, 18, 3, 26, 20, 2, 28, 19, 2]
theorem n16b1_1 : Row (2 * 16 - 1) 73 (1 * ((16 - 1) * (3 * 16 + 2))) n16b1G n16b1A1 n16b1Q1 := by
  decide +kernel
theorem n16b1_s1 : 2 * (∑ i ∈ range 73, per 73 n16b1A1 i) + 1 ≤ (2 * 16 ^ 2 - 1) * 73 * 1 := by
  decide +kernel

theorem case_n16b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 16 (t * ((16 - 1) * (3 * 16 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 16 73 1 1 (by norm_num) (by norm_num) (by norm_num) n16b1_1 n16b1_1
      (Nat.le_of_succ_le n16b1_s1) n16b1_s1 c

/-! ### r = 17, period 76 -/
def n17b1G : List ℕ :=
  [21, 12, 12, 21, 12, 13, 20, 13, 11, 21, 12, 10, 22, 11, 10, 21, 12, 10, 23, 10, 11, 22, 11, 12,
   21, 12, 13, 20, 13, 14, 19, 14, 15, 18, 15, 16, 17, 16, 17, 16, 17, 16, 15, 18, 15, 14, 19, 14,
   13, 20, 13, 12, 21, 12, 11, 22, 11, 10, 23, 10, 12, 21, 10, 11, 22, 10, 12, 21, 11, 13, 20, 13,
   12, 21, 12, 12]
def n17b1A1 : List ℕ :=
  [666, 107, 84, 664, 132, 63, 658, 160, 43, 649, 187, 28, 636, 213, 19, 618, 241, 10, 598, 266,
   11, 572, 291, 12, 546, 316, 13, 520, 341, 14, 494, 366, 15, 468, 391, 16, 442, 416, 17, 416,
   442, 16, 391, 468, 15, 366, 494, 14, 341, 520, 13, 316, 546, 12, 291, 572, 11, 266, 598, 10,
   241, 618, 19, 213, 636, 28, 187, 649, 43, 160, 658, 63, 132, 664, 84, 107]
def n17b1Q1 : List ℕ :=
  [32, 9, 7, 32, 11, 5, 33, 13, 4, 31, 16, 3, 29, 20, 2, 30, 21, 1, 26, 27, 1, 26, 27, 1, 26, 27,
   1, 26, 27, 1, 26, 27, 1, 26, 27, 1, 26, 26, 1, 26, 26, 1, 27, 26, 1, 27, 26, 1, 27, 26, 1, 27,
   26, 1, 27, 26, 1, 27, 26, 1, 21, 30, 2, 20, 29, 3, 16, 31, 4, 13, 33, 5, 11, 32, 7, 9]
theorem n17b1_1 : Row (2 * 17 - 1) 76 (1 * ((17 - 1) * (3 * 17 + 2))) n17b1G n17b1A1 n17b1Q1 := by
  decide +kernel
theorem n17b1_s1 : 2 * (∑ i ∈ range 76, per 76 n17b1A1 i) + 1 ≤ (2 * 17 ^ 2 - 1) * 76 * 1 := by
  decide +kernel

theorem case_n17b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 17 (t * ((17 - 1) * (3 * 17 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 17 76 1 1 (by norm_num) (by norm_num) (by norm_num) n17b1_1 n17b1_1
      (Nat.le_of_succ_le n17b1_s1) n17b1_s1 c

/-! ### r = 18, period 85 -/
def n18b1G : List ℕ :=
  [25, 10, 13, 22, 13, 13, 22, 13, 10, 25, 10, 8, 25, 10, 8, 26, 9, 8, 26, 9, 11, 24, 11, 12, 23,
   12, 4, 23, 12, 13, 22, 13, 15, 20, 15, 13, 18, 17, 9, 18, 17, 7, 17, 17, 7, 17, 18, 9, 17, 18,
   13, 15, 20, 15, 13, 22, 13, 12, 23, 4, 12, 23, 12, 11, 24, 11, 9, 26, 8, 9, 26, 8, 10, 25, 8,
   10, 25, 10, 13, 22, 13, 13, 22, 13, 10]
def n18b1A1 : List ℕ :=
  [786, 99, 77, 782, 129, 51, 776, 161, 28, 766, 189, 16, 749, 217, 8, 728, 244, 8, 701, 270, 11,
   672, 297, 12, 644, 324, 11, 620, 348, 13, 592, 374, 15, 564, 402, 13, 538, 431, 9, 513, 459, 7,
   487, 487, 7, 459, 513, 9, 431, 538, 13, 402, 564, 15, 374, 592, 13, 348, 620, 11, 324, 644, 12,
   297, 672, 11, 270, 701, 8, 244, 728, 8, 217, 749, 16, 189, 766, 28, 161, 776, 51, 129, 782, 77,
   99]
def n18b1Q1 : List ℕ :=
  [32, 10, 6, 36, 10, 4, 36, 13, 3, 31, 19, 2, 30, 22, 1, 28, 28, 1, 27, 30, 1, 28, 27, 1, 28, 27,
   3, 27, 29, 1, 27, 29, 1, 29, 27, 1, 30, 26, 1, 29, 27, 1, 29, 29, 1, 27, 29, 1, 26, 30, 1, 27,
   29, 1, 29, 27, 1, 29, 27, 3, 27, 28, 1, 27, 28, 1, 30, 27, 1, 28, 28, 1, 22, 30, 2, 19, 31, 3,
   13, 36, 4, 10, 36, 6, 10]
theorem n18b1_1 : Row (2 * 18 - 1) 85 (1 * ((18 - 1) * (3 * 18 + 2))) n18b1G n18b1A1 n18b1Q1 := by
  decide +kernel
theorem n18b1_s1 : 2 * (∑ i ∈ range 85, per 85 n18b1A1 i) + 1 ≤ (2 * 18 ^ 2 - 1) * 85 * 1 := by
  decide +kernel

theorem case_n18b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 18 (t * ((18 - 1) * (3 * 18 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 18 85 1 1 (by norm_num) (by norm_num) (by norm_num) n18b1_1 n18b1_1
      (Nat.le_of_succ_le n18b1_s1) n18b1_s1 c

/-! ### r = 19, period 94 -/
def n19b1G : List ℕ :=
  [25, 12, 11, 26, 11, 11, 25, 12, 10, 27, 10, 6, 30, 7, 8, 29, 8, 10, 27, 10, 9, 27, 10, 10, 26,
   11, 11, 25, 12, 12, 24, 13, 13, 23, 14, 14, 22, 15, 15, 21, 16, 16, 21, 16, 10, 19, 18, 19, 18,
   19, 10, 16, 21, 16, 16, 21, 15, 15, 22, 14, 14, 23, 13, 13, 24, 12, 12, 25, 11, 11, 26, 10, 10,
   27, 9, 10, 27, 10, 8, 29, 8, 7, 30, 6, 10, 27, 10, 12, 25, 11, 11, 26, 11, 12]
def n19b1A1 : List ℕ :=
  [909, 95, 66, 907, 124, 43, 899, 156, 20, 888, 187, 6, 870, 215, 8, 840, 243, 10, 810, 272, 9,
   782, 300, 10, 753, 328, 11, 724, 356, 12, 695, 384, 13, 666, 412, 14, 637, 440, 15, 608, 468,
   16, 579, 495, 19, 550, 522, 19, 522, 550, 19, 495, 579, 16, 468, 608, 15, 440, 637, 14, 412,
   666, 13, 384, 695, 12, 356, 724, 11, 328, 753, 10, 300, 782, 9, 272, 810, 10, 243, 840, 8, 215,
   870, 6, 187, 888, 20, 156, 899, 43, 124, 907, 66, 95]
def n19b1Q1 : List ℕ :=
  [37, 8, 6, 35, 12, 4, 36, 13, 2, 33, 19, 1, 29, 31, 1, 29, 31, 1, 30, 28, 1, 29, 30, 1, 29, 30,
   1, 29, 30, 1, 29, 30, 1, 29, 30, 1, 29, 30, 1, 29, 30, 1, 28, 31, 2, 29, 29, 1, 29, 29, 2, 31,
   28, 1, 30, 29, 1, 30, 29, 1, 30, 29, 1, 30, 29, 1, 30, 29, 1, 30, 29, 1, 30, 29, 1, 28, 30, 1,
   31, 29, 1, 31, 29, 1, 19, 33, 2, 13, 36, 4, 12, 35, 6, 8]
theorem n19b1_1 : Row (2 * 19 - 1) 94 (1 * ((19 - 1) * (3 * 19 + 2))) n19b1G n19b1A1 n19b1Q1 := by
  decide +kernel
theorem n19b1_s1 : 2 * (∑ i ∈ range 94, per 94 n19b1A1 i) + 1 ≤ (2 * 19 ^ 2 - 1) * 94 * 1 := by
  decide +kernel

theorem case_n19b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 19 (t * ((19 - 1) * (3 * 19 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 19 94 1 1 (by norm_num) (by norm_num) (by norm_num) n19b1_1 n19b1_1
      (Nat.le_of_succ_le n19b1_s1) n19b1_s1 c

/-! ### r = 20, period 100 -/
def n20b1G : List ℕ :=
  [27, 12, 11, 28, 11, 10, 28, 11, 8, 30, 9, 9, 30, 9, 10, 29, 10, 3, 30, 9, 4, 30, 9, 9, 28, 11,
   10, 28, 11, 14, 25, 14, 11, 24, 15, 8, 24, 15, 8, 23, 16, 8, 22, 17, 8, 21, 18, 8, 22, 17, 15,
   17, 22, 8, 18, 21, 8, 17, 22, 8, 16, 23, 8, 15, 24, 8, 15, 24, 11, 14, 25, 14, 11, 28, 10, 11,
   28, 9, 9, 30, 4, 9, 30, 3, 10, 29, 10, 9, 30, 9, 9, 30, 8, 11, 28, 10, 11, 28, 11, 12]
def n20b1A1 : List ℕ :=
  [1010, 103, 74, 1008, 132, 50, 1001, 163, 29, 990, 192, 18, 970, 223, 10, 946, 255, 3, 921, 285,
   4, 890, 314, 9, 856, 344, 10, 825, 373, 14, 792, 404, 11, 764, 435, 8, 736, 465, 8, 706, 495,
   8, 676, 525, 8, 646, 555, 8, 616, 582, 15, 582, 616, 8, 555, 646, 8, 525, 676, 8, 495, 706, 8,
   465, 736, 8, 435, 764, 11, 404, 792, 14, 373, 825, 10, 344, 856, 9, 314, 890, 4, 285, 921, 3,
   255, 946, 10, 223, 970, 18, 192, 990, 29, 163, 1001, 50, 132, 1008, 74, 103]
def n20b1Q1 : List ℕ :=
  [38, 9, 7, 36, 12, 5, 36, 15, 4, 33, 22, 2, 33, 25, 1, 33, 26, 1, 31, 32, 1, 30, 35, 1, 31, 32,
   1, 30, 34, 1, 32, 29, 1, 32, 29, 1, 31, 31, 1, 31, 31, 1, 31, 31, 1, 31, 31, 1, 28, 35, 1, 35,
   28, 1, 31, 31, 1, 31, 31, 1, 31, 31, 1, 31, 31, 1, 29, 32, 1, 29, 32, 1, 34, 30, 1, 32, 31, 1,
   35, 30, 1, 32, 31, 1, 26, 33, 1, 25, 33, 2, 22, 33, 4, 15, 36, 5, 12, 36, 7, 9]
theorem n20b1_1 : Row (2 * 20 - 1) 100 (1 * ((20 - 1) * (3 * 20 + 2))) n20b1G n20b1A1 n20b1Q1 := by
  decide +kernel
theorem n20b1_s1 : 2 * (∑ i ∈ range 100, per 100 n20b1A1 i) + 1 ≤ (2 * 20 ^ 2 - 1) * 100 * 1 := by
  decide +kernel

theorem case_n20b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 20 (t * ((20 - 1) * (3 * 20 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 20 100 1 1 (by norm_num) (by norm_num) (by norm_num) n20b1_1 n20b1_1
      (Nat.le_of_succ_le n20b1_s1) n20b1_s1 c

/-! ### r = 21, period 100 -/
def n21b1G : List ℕ :=
  [24, 17, 14, 27, 14, 14, 27, 14, 12, 29, 12, 10, 31, 10, 11, 29, 12, 11, 30, 11, 10, 30, 11, 11,
   29, 12, 12, 28, 13, 13, 27, 14, 14, 26, 15, 15, 25, 16, 16, 24, 17, 17, 23, 18, 18, 23, 18, 11,
   21, 20, 21, 20, 21, 11, 18, 23, 18, 18, 23, 17, 17, 24, 16, 16, 25, 15, 15, 26, 14, 14, 27, 13,
   13, 28, 12, 12, 29, 11, 11, 30, 10, 11, 30, 11, 12, 29, 11, 10, 31, 10, 12, 29, 12, 14, 27, 14,
   14, 27, 14, 17]
def n21b1A1 : List ℕ :=
  [1075, 135, 98, 1074, 168, 70, 1067, 203, 45, 1056, 236, 28, 1039, 267, 21, 1014, 300, 11, 990,
   332, 10, 959, 363, 11, 927, 394, 12, 895, 425, 13, 863, 456, 14, 831, 487, 15, 799, 518, 16,
   767, 549, 17, 735, 580, 18, 703, 610, 21, 671, 640, 21, 640, 671, 21, 610, 703, 18, 580, 735,
   17, 549, 767, 16, 518, 799, 15, 487, 831, 14, 456, 863, 13, 425, 895, 12, 394, 927, 11, 363,
   959, 10, 332, 990, 11, 300, 1014, 21, 267, 1039, 28, 236, 1056, 45, 203, 1067, 70, 168, 1074,
   98, 135]
def n21b1Q1 : List ℕ :=
  [45, 8, 7, 40, 12, 5, 40, 15, 4, 37, 20, 3, 34, 27, 2, 35, 25, 1, 33, 31, 1, 32, 33, 1, 32, 33,
   1, 32, 33, 1, 32, 33, 1, 32, 33, 1, 32, 33, 1, 32, 33, 1, 32, 33, 1, 31, 34, 2, 32, 32, 1, 32,
   32, 2, 34, 31, 1, 33, 32, 1, 33, 32, 1, 33, 32, 1, 33, 32, 1, 33, 32, 1, 33, 32, 1, 33, 32, 1,
   33, 32, 1, 31, 33, 1, 25, 35, 2, 27, 34, 3, 20, 37, 4, 15, 40, 5, 12, 40, 7, 8]
theorem n21b1_1 : Row (2 * 21 - 1) 100 (1 * ((21 - 1) * (3 * 21 + 2))) n21b1G n21b1A1 n21b1Q1 := by
  decide +kernel
theorem n21b1_s1 : 2 * (∑ i ∈ range 100, per 100 n21b1A1 i) + 1 ≤ (2 * 21 ^ 2 - 1) * 100 * 1 := by
  decide +kernel

theorem case_n21b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 21 (t * ((21 - 1) * (3 * 21 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 21 100 1 1 (by norm_num) (by norm_num) (by norm_num) n21b1_1 n21b1_1
      (Nat.le_of_succ_le n21b1_s1) n21b1_s1 c

/-! ### r = 22, period 109 -/
def n22b1G : List ℕ :=
  [31, 12, 13, 30, 13, 13, 30, 13, 11, 32, 11, 10, 32, 11, 12, 31, 12, 6, 33, 10, 11, 32, 11, 10,
   32, 11, 13, 30, 13, 11, 30, 13, 14, 29, 14, 9, 28, 15, 19, 24, 19, 12, 26, 17, 14, 23, 20, 10,
   22, 21, 3, 21, 22, 1, 21, 21, 1, 22, 21, 3, 21, 22, 10, 20, 23, 14, 17, 26, 12, 19, 24, 19, 15,
   28, 9, 14, 29, 14, 13, 30, 11, 13, 30, 13, 11, 32, 10, 11, 32, 11, 10, 33, 6, 12, 31, 12, 11,
   32, 10, 11, 32, 11, 13, 30, 13, 13, 30, 13, 12]
def n22b1A1 : List ℕ :=
  [1203, 132, 104, 1200, 164, 77, 1193, 198, 53, 1182, 230, 37, 1165, 263, 24, 1143, 298, 12,
   1120, 330, 11, 1088, 363, 10, 1056, 395, 13, 1021, 429, 11, 989, 461, 14, 954, 493, 17, 920,
   524, 19, 886, 560, 12, 857, 592, 14, 823, 627, 10, 792, 662, 6, 762, 697, 1, 731, 731, 1, 697,
   762, 6, 662, 792, 10, 627, 823, 14, 592, 857, 12, 560, 886, 19, 524, 920, 17, 493, 954, 14,
   461, 989, 11, 429, 1021, 13, 395, 1056, 10, 363, 1088, 11, 330, 1120, 12, 298, 1143, 24, 263,
   1165, 37, 230, 1182, 53, 198, 1193, 77, 164, 1200, 104, 132]
def n22b1Q1 : List ℕ :=
  [39, 11, 8, 40, 13, 6, 40, 16, 5, 37, 21, 4, 37, 24, 2, 37, 25, 2, 34, 33, 1, 34, 33, 1, 33, 36,
   1, 35, 33, 1, 33, 36, 1, 33, 36, 2, 33, 35, 1, 37, 30, 1, 33, 35, 1, 36, 32, 1, 36, 32, 2, 37,
   32, 1, 35, 35, 1, 32, 37, 2, 32, 36, 1, 32, 36, 1, 35, 33, 1, 30, 37, 1, 35, 33, 2, 36, 33, 1,
   36, 33, 1, 33, 35, 1, 36, 33, 1, 33, 34, 1, 33, 34, 2, 25, 37, 2, 24, 37, 4, 21, 37, 5, 16, 40,
   6, 13, 40, 8, 11]
theorem n22b1_1 : Row (2 * 22 - 1) 109 (1 * ((22 - 1) * (3 * 22 + 2))) n22b1G n22b1A1 n22b1Q1 := by
  decide +kernel
theorem n22b1_s1 : 2 * (∑ i ∈ range 109, per 109 n22b1A1 i) + 1 ≤ (2 * 22 ^ 2 - 1) * 109 * 1 := by
  decide +kernel

theorem case_n22b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 22 (t * ((22 - 1) * (3 * 22 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 22 109 1 1 (by norm_num) (by norm_num) (by norm_num) n22b1_1 n22b1_1
      (Nat.le_of_succ_le n22b1_s1) n22b1_s1 c

/-! ### r = 23, period 109 -/
def n23b1G : List ℕ :=
  [27, 18, 15, 30, 15, 15, 30, 15, 13, 32, 13, 15, 30, 15, 12, 32, 13, 11, 34, 11, 10, 32, 13, 5,
   32, 13, 4, 31, 14, 3, 31, 14, 5, 30, 15, 7, 30, 15, 12, 27, 18, 11, 26, 19, 10, 25, 20, 9, 24,
   21, 8, 26, 19, 16, 22, 22, 16, 19, 26, 8, 21, 24, 9, 20, 25, 10, 19, 26, 11, 18, 27, 12, 15,
   30, 7, 15, 30, 5, 14, 31, 3, 14, 31, 4, 13, 32, 5, 13, 32, 10, 11, 34, 11, 13, 32, 12, 15, 30,
   15, 13, 32, 13, 15, 30, 15, 15, 30, 15, 18]
def n23b1A1 : List ℕ :=
  [1291, 160, 120, 1290, 195, 90, 1283, 232, 63, 1272, 267, 44, 1254, 306, 23, 1235, 343, 11,
   1209, 378, 10, 1175, 414, 5, 1144, 449, 4, 1110, 484, 3, 1076, 518, 5, 1040, 552, 7, 1004, 585,
   12, 966, 620, 11, 932, 655, 10, 898, 690, 9, 864, 725, 8, 830, 756, 16, 791, 791, 16, 756, 830,
   8, 725, 864, 9, 690, 898, 10, 655, 932, 11, 620, 966, 12, 585, 1004, 7, 552, 1040, 5, 518,
   1076, 3, 484, 1110, 4, 449, 1144, 5, 414, 1175, 10, 378, 1209, 11, 343, 1235, 23, 306, 1254,
   44, 267, 1272, 63, 232, 1283, 90, 195, 1290, 120, 160]
def n23b1Q1 : List ℕ :=
  [48, 9, 8, 43, 13, 6, 43, 16, 5, 40, 21, 3, 42, 21, 2, 39, 27, 1, 36, 35, 1, 37, 32, 1, 36, 35,
   1, 36, 35, 1, 35, 37, 1, 35, 37, 1, 34, 39, 1, 36, 35, 1, 36, 35, 1, 36, 35, 1, 36, 35, 1, 32,
   40, 1, 36, 36, 1, 40, 32, 1, 35, 36, 1, 35, 36, 1, 35, 36, 1, 35, 36, 1, 39, 34, 1, 37, 35, 1,
   37, 35, 1, 35, 36, 1, 35, 36, 1, 32, 37, 1, 35, 36, 1, 27, 39, 2, 21, 42, 3, 21, 40, 5, 16, 43,
   6, 13, 43, 8, 9]
theorem n23b1_1 : Row (2 * 23 - 1) 109 (1 * ((23 - 1) * (3 * 23 + 2))) n23b1G n23b1A1 n23b1Q1 := by
  decide +kernel
theorem n23b1_s1 : 2 * (∑ i ∈ range 109, per 109 n23b1A1 i) + 1 ≤ (2 * 23 ^ 2 - 1) * 109 * 1 := by
  decide +kernel

theorem case_n23b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 23 (t * ((23 - 1) * (3 * 23 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 23 109 1 1 (by norm_num) (by norm_num) (by norm_num) n23b1_1 n23b1_1
      (Nat.le_of_succ_le n23b1_s1) n23b1_s1 c

/-! ### r = 24, period 124 -/
def n24b1G : List ℕ :=
  [35, 11, 12, 35, 12, 12, 34, 13, 10, 37, 10, 7, 38, 9, 5, 38, 9, 1, 38, 9, 2, 37, 10, 3, 36, 11,
   4, 36, 11, 9, 33, 14, 6, 32, 15, 3, 33, 14, 7, 32, 15, 11, 29, 18, 8, 29, 18, 8, 28, 19, 8, 27,
   20, 8, 29, 18, 18, 25, 22, 18, 27, 20, 27, 20, 27, 18, 22, 25, 18, 18, 29, 8, 20, 27, 8, 19,
   28, 8, 18, 29, 8, 18, 29, 11, 15, 32, 7, 14, 33, 3, 15, 32, 6, 14, 33, 9, 11, 36, 4, 11, 36, 3,
   10, 37, 2, 9, 38, 1, 9, 38, 5, 9, 38, 7, 10, 37, 10, 13, 34, 12, 12, 35, 12, 11]
def n24b1A1 : List ℕ :=
  [1503, 121, 89, 1500, 156, 59, 1492, 195, 30, 1480, 232, 14, 1458, 269, 5, 1429, 306, 1, 1396,
   342, 2, 1359, 378, 3, 1322, 414, 4, 1285, 449, 9, 1245, 486, 6, 1211, 523, 3, 1177, 558, 7,
   1138, 593, 11, 1099, 630, 8, 1065, 666, 8, 1029, 702, 8, 993, 738, 8, 957, 770, 18, 915, 806,
   18, 879, 838, 27, 838, 879, 18, 806, 915, 18, 770, 957, 8, 738, 993, 8, 702, 1029, 8, 666,
   1065, 8, 630, 1099, 11, 593, 1138, 7, 558, 1177, 3, 523, 1211, 6, 486, 1245, 9, 449, 1285, 4,
   414, 1322, 3, 378, 1359, 2, 342, 1396, 1, 306, 1429, 5, 269, 1458, 14, 232, 1480, 30, 195,
   1492, 59, 156, 1500, 89, 121]
def n24b1Q1 : List ℕ :=
  [43, 11, 8, 43, 13, 5, 44, 15, 3, 40, 24, 2, 39, 30, 1, 38, 34, 1, 37, 38, 1, 37, 38, 1, 37, 38,
   1, 36, 41, 1, 38, 35, 1, 38, 35, 1, 36, 40, 1, 36, 40, 1, 38, 35, 1, 37, 37, 1, 37, 37, 1, 37,
   37, 1, 33, 43, 1, 37, 37, 1, 33, 42, 1, 42, 33, 1, 37, 37, 1, 43, 33, 1, 37, 37, 1, 37, 37, 1,
   37, 37, 1, 35, 38, 1, 40, 36, 1, 40, 36, 1, 35, 38, 1, 35, 38, 1, 41, 36, 1, 38, 37, 1, 38, 37,
   1, 38, 37, 1, 34, 38, 1, 30, 39, 2, 24, 40, 3, 15, 44, 5, 13, 43, 8, 11]
theorem n24b1_1 : Row (2 * 24 - 1) 124 (1 * ((24 - 1) * (3 * 24 + 2))) n24b1G n24b1A1 n24b1Q1 := by
  decide +kernel
theorem n24b1_s1 : 2 * (∑ i ∈ range 124, per 124 n24b1A1 i) + 1 ≤ (2 * 24 ^ 2 - 1) * 124 * 1 := by
  decide +kernel

theorem case_n24b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 24 (t * ((24 - 1) * (3 * 24 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 24 124 1 1 (by norm_num) (by norm_num) (by norm_num) n24b1_1 n24b1_1
      (Nat.le_of_succ_le n24b1_s1) n24b1_s1 c

/-! ### r = 25, period 127 -/
def n25b1G : List ℕ :=
  [37, 12, 12, 37, 12, 13, 36, 13, 13, 36, 13, 10, 38, 11, 13, 36, 13, 9, 39, 10, 8, 38, 11, 7,
   38, 11, 10, 35, 14, 5, 35, 14, 4, 34, 15, 3, 33, 16, 2, 33, 16, 4, 32, 17, 6, 32, 17, 11, 29,
   20, 10, 28, 21, 9, 27, 22, 8, 29, 20, 16, 25, 24, 15, 24, 24, 15, 24, 25, 16, 20, 29, 8, 22,
   27, 9, 21, 28, 10, 20, 29, 11, 17, 32, 6, 17, 32, 4, 16, 33, 2, 16, 33, 3, 15, 34, 4, 14, 35,
   5, 14, 35, 10, 11, 38, 7, 11, 38, 8, 10, 39, 9, 13, 36, 13, 11, 38, 10, 13, 36, 13, 13, 36, 13,
   12, 37, 12, 12]
def n25b1A1 : List ℕ :=
  [1594, 149, 118, 1591, 182, 91, 1582, 219, 64, 1570, 258, 40, 1554, 295, 26, 1529, 336, 9, 1504,
   374, 8, 1467, 412, 7, 1430, 449, 10, 1390, 488, 5, 1356, 526, 4, 1319, 564, 3, 1282, 602, 2,
   1245, 639, 4, 1206, 676, 6, 1167, 712, 11, 1126, 750, 10, 1089, 788, 9, 1052, 826, 8, 1015,
   860, 16, 973, 898, 15, 936, 936, 15, 898, 973, 16, 860, 1015, 8, 826, 1052, 9, 788, 1089, 10,
   750, 1126, 11, 712, 1167, 6, 676, 1206, 4, 639, 1245, 2, 602, 1282, 3, 564, 1319, 4, 526, 1356,
   5, 488, 1390, 10, 449, 1430, 7, 412, 1467, 8, 374, 1504, 9, 336, 1529, 26, 295, 1554, 40, 258,
   1570, 64, 219, 1582, 91, 182, 1591, 118, 149]
def n25b1Q1 : List ℕ :=
  [44, 13, 10, 43, 16, 7, 44, 17, 5, 44, 20, 4, 41, 27, 2, 43, 26, 1, 39, 38, 1, 39, 38, 1, 38,
   41, 1, 40, 35, 1, 39, 38, 1, 39, 38, 1, 39, 38, 1, 38, 40, 1, 38, 40, 1, 37, 42, 1, 39, 38, 1,
   39, 38, 1, 39, 38, 1, 35, 43, 1, 39, 38, 1, 39, 39, 1, 38, 39, 1, 43, 35, 1, 38, 39, 1, 38, 39,
   1, 38, 39, 1, 42, 37, 1, 40, 38, 1, 40, 38, 1, 38, 39, 1, 38, 39, 1, 38, 39, 1, 35, 40, 1, 41,
   38, 1, 38, 39, 1, 38, 39, 1, 26, 43, 2, 27, 41, 4, 20, 44, 5, 17, 44, 7, 16, 43, 10, 13]
theorem n25b1_1 : Row (2 * 25 - 1) 127 (1 * ((25 - 1) * (3 * 25 + 2))) n25b1G n25b1A1 n25b1Q1 := by
  decide +kernel
theorem n25b1_s1 : 2 * (∑ i ∈ range 127, per 127 n25b1A1 i) + 1 ≤ (2 * 25 ^ 2 - 1) * 127 * 1 := by
  decide +kernel

theorem case_n25b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 25 (t * ((25 - 1) * (3 * 25 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 25 127 1 1 (by norm_num) (by norm_num) (by norm_num) n25b1_1 n25b1_1
      (Nat.le_of_succ_le n25b1_s1) n25b1_s1 c

/-! ### r = 26, period 133 -/
def n26b1G : List ℕ :=
  [39, 12, 14, 37, 14, 13, 38, 13, 13, 38, 13, 13, 38, 13, 10, 40, 11, 10, 41, 10, 10, 40, 11, 10,
   40, 11, 14, 37, 14, 10, 37, 14, 10, 37, 14, 13, 36, 15, 16, 35, 16, 10, 33, 18, 19, 32, 19, 18,
   32, 19, 20, 28, 23, 13, 30, 21, 15, 29, 22, 17, 26, 25, 13, 25, 26, 3, 25, 25, 3, 26, 25, 13,
   25, 26, 17, 22, 29, 15, 21, 30, 13, 23, 28, 20, 19, 32, 18, 19, 32, 19, 18, 33, 10, 16, 35, 16,
   15, 36, 13, 14, 37, 10, 14, 37, 10, 14, 37, 14, 11, 40, 10, 11, 40, 10, 10, 41, 10, 11, 40, 10,
   13, 38, 13, 13, 38, 13, 13, 38, 13, 14, 37, 14, 12]
def n26b1A1 : List ℕ :=
  [1733, 156, 124, 1729, 194, 91, 1722, 233, 63, 1709, 273, 39, 1691, 315, 19, 1668, 355, 10,
   1636, 394, 10, 1597, 433, 10, 1558, 471, 14, 1516, 511, 10, 1480, 550, 10, 1441, 588, 13, 1400,
   626, 16, 1359, 664, 20, 1318, 702, 19, 1280, 741, 18, 1242, 779, 20, 1202, 821, 13, 1167, 859,
   15, 1127, 897, 17, 1087, 938, 13, 1050, 979, 9, 1016, 1016, 9, 979, 1050, 13, 938, 1087, 17,
   897, 1127, 15, 859, 1167, 13, 821, 1202, 20, 779, 1242, 18, 741, 1280, 19, 702, 1318, 20, 664,
   1359, 16, 626, 1400, 13, 588, 1441, 10, 550, 1480, 10, 511, 1516, 14, 471, 1558, 10, 433, 1597,
   10, 394, 1636, 10, 355, 1668, 19, 315, 1691, 39, 273, 1709, 63, 233, 1722, 91, 194, 1729, 124,
   156]
def n26b1Q1 : List ℕ :=
  [45, 13, 9, 47, 14, 7, 46, 18, 5, 45, 21, 3, 45, 25, 2, 42, 33, 1, 40, 40, 1, 40, 40, 1, 39, 43,
   1, 41, 37, 1, 40, 40, 1, 39, 42, 1, 39, 42, 1, 39, 42, 2, 40, 39, 1, 40, 39, 1, 39, 41, 1, 43,
   36, 1, 39, 41, 1, 39, 41, 1, 42, 38, 1, 42, 38, 3, 41, 41, 3, 38, 42, 1, 38, 42, 1, 41, 39, 1,
   41, 39, 1, 36, 43, 1, 41, 39, 1, 39, 40, 1, 39, 40, 2, 42, 39, 1, 42, 39, 1, 42, 39, 1, 40, 40,
   1, 37, 41, 1, 43, 39, 1, 40, 40, 1, 40, 40, 1, 33, 42, 2, 25, 45, 3, 21, 45, 5, 18, 46, 7, 14,
   47, 9, 13]
theorem n26b1_1 : Row (2 * 26 - 1) 133 (1 * ((26 - 1) * (3 * 26 + 2))) n26b1G n26b1A1 n26b1Q1 := by
  decide +kernel
theorem n26b1_s1 : 2 * (∑ i ∈ range 133, per 133 n26b1A1 i) + 1 ≤ (2 * 26 ^ 2 - 1) * 133 * 1 := by
  decide +kernel

theorem case_n26b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 26 (t * ((26 - 1) * (3 * 26 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 26 133 1 1 (by norm_num) (by norm_num) (by norm_num) n26b1_1 n26b1_1
      (Nat.le_of_succ_le n26b1_s1) n26b1_s1 c

/-! ### r = 27, period 127 -/
def n27b1G : List ℕ :=
  [34, 19, 18, 34, 19, 18, 35, 18, 18, 35, 18, 16, 35, 18, 17, 36, 17, 14, 37, 16, 13, 39, 14, 8,
   38, 15, 3, 38, 15, 2, 37, 16, 1, 38, 15, 7, 36, 17, 9, 35, 18, 11, 34, 19, 13, 32, 21, 12, 31,
   22, 11, 30, 23, 10, 29, 24, 9, 31, 22, 17, 27, 26, 16, 26, 26, 16, 26, 27, 17, 22, 31, 9, 24,
   29, 10, 23, 30, 11, 22, 31, 12, 21, 32, 13, 19, 34, 11, 18, 35, 9, 17, 36, 7, 15, 38, 1, 16,
   37, 2, 15, 38, 3, 15, 38, 8, 14, 39, 13, 16, 37, 14, 17, 36, 17, 18, 35, 16, 18, 35, 18, 18,
   35, 18, 19, 34, 18, 19]
def n27b1A1 : List ℕ :=
  [1769, 221, 180, 1767, 263, 142, 1761, 306, 108, 1750, 350, 78, 1735, 395, 50, 1716, 440, 28,
   1692, 484, 13, 1662, 526, 8, 1625, 568, 3, 1588, 609, 2, 1548, 650, 1, 1508, 689, 7, 1463, 729,
   9, 1421, 769, 11, 1379, 809, 13, 1337, 850, 12, 1297, 891, 11, 1257, 932, 10, 1217, 973, 9,
   1177, 1010, 17, 1132, 1051, 16, 1092, 1092, 16, 1051, 1132, 17, 1010, 1177, 9, 973, 1217, 10,
   932, 1257, 11, 891, 1297, 12, 850, 1337, 13, 809, 1379, 11, 769, 1421, 9, 729, 1463, 7, 689,
   1508, 1, 650, 1548, 2, 609, 1588, 3, 568, 1625, 8, 526, 1662, 13, 484, 1692, 28, 440, 1716, 50,
   395, 1735, 78, 350, 1750, 108, 306, 1761, 142, 263, 1767, 180, 221]
def n27b1Q1 : List ℕ :=
  [53, 12, 10, 52, 14, 8, 51, 17, 6, 50, 20, 5, 50, 22, 3, 48, 26, 2, 46, 31, 1, 43, 38, 1, 43,
   38, 1, 42, 41, 1, 42, 41, 1, 40, 46, 1, 41, 43, 1, 41, 43, 1, 41, 43, 1, 42, 41, 1, 42, 41, 1,
   42, 41, 1, 42, 41, 1, 38, 46, 1, 42, 41, 1, 42, 42, 1, 41, 42, 1, 46, 38, 1, 41, 42, 1, 41, 42,
   1, 41, 42, 1, 41, 42, 1, 43, 41, 1, 43, 41, 1, 43, 41, 1, 46, 40, 1, 41, 42, 1, 41, 42, 1, 38,
   43, 1, 38, 43, 1, 31, 46, 2, 26, 48, 3, 22, 50, 5, 20, 50, 6, 17, 51, 8, 14, 52, 10, 12]
theorem n27b1_1 : Row (2 * 27 - 1) 127 (1 * ((27 - 1) * (3 * 27 + 2))) n27b1G n27b1A1 n27b1Q1 := by
  decide +kernel
theorem n27b1_s1 : 2 * (∑ i ∈ range 127, per 127 n27b1A1 i) + 1 ≤ (2 * 27 ^ 2 - 1) * 127 * 1 := by
  decide +kernel

theorem case_n27b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 27 (t * ((27 - 1) * (3 * 27 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 27 127 1 1 (by norm_num) (by norm_num) (by norm_num) n27b1_1 n27b1_1
      (Nat.le_of_succ_le n27b1_s1) n27b1_s1 c

/-! ### r = 28, period 145 -/
def n28b1G : List ℕ :=
  [42, 13, 15, 40, 15, 14, 41, 14, 12, 43, 12, 13, 42, 13, 8, 45, 10, 10, 45, 10, 11, 44, 11, 12,
   43, 12, 13, 42, 13, 13, 41, 14, 13, 41, 14, 16, 39, 16, 15, 40, 15, 11, 37, 18, 21, 34, 21, 13,
   36, 19, 8, 35, 20, 18, 34, 21, 20, 33, 22, 22, 32, 23, 24, 30, 25, 22, 27, 28, 14, 28, 27, 12,
   27, 27, 12, 27, 28, 14, 28, 27, 22, 25, 30, 24, 23, 32, 22, 22, 33, 20, 21, 34, 18, 20, 35, 8,
   19, 36, 13, 21, 34, 21, 18, 37, 11, 15, 40, 15, 16, 39, 16, 14, 41, 13, 14, 41, 13, 13, 42, 13,
   12, 43, 12, 11, 44, 11, 10, 45, 10, 10, 45, 8, 13, 42, 13, 12, 43, 12, 14, 41, 14, 15, 40, 15,
   13]
def n28b1A1 : List ℕ :=
  [2041, 165, 129, 2037, 207, 92, 2030, 250, 60, 2017, 292, 38, 1995, 337, 16, 1971, 379, 10,
   1934, 421, 11, 1891, 463, 12, 1848, 505, 13, 1805, 547, 13, 1763, 589, 13, 1721, 630, 16, 1677,
   672, 15, 1636, 712, 22, 1590, 753, 21, 1549, 798, 13, 1512, 839, 16, 1469, 879, 18, 1426, 920,
   20, 1383, 961, 22, 1340, 1002, 24, 1297, 1045, 22, 1256, 1091, 14, 1218, 1134, 12, 1177, 1177,
   12, 1134, 1218, 14, 1091, 1256, 22, 1045, 1297, 24, 1002, 1340, 22, 961, 1383, 20, 920, 1426,
   18, 879, 1469, 16, 839, 1512, 13, 798, 1549, 21, 753, 1590, 22, 712, 1636, 15, 672, 1677, 16,
   630, 1721, 13, 589, 1763, 13, 547, 1805, 13, 505, 1848, 12, 463, 1891, 11, 421, 1934, 10, 379,
   1971, 16, 337, 1995, 38, 292, 2017, 60, 250, 2030, 92, 207, 2037, 129, 165]
def n28b1Q1 : List ℕ :=
  [49, 13, 9, 51, 14, 7, 50, 18, 5, 47, 25, 3, 48, 26, 2, 44, 38, 1, 43, 43, 1, 43, 43, 1, 43, 43,
   1, 43, 43, 1, 43, 43, 1, 42, 45, 1, 43, 42, 1, 41, 48, 2, 43, 42, 1, 46, 38, 1, 42, 45, 2, 42,
   44, 1, 42, 44, 1, 42, 44, 1, 42, 44, 1, 44, 42, 1, 47, 39, 1, 44, 42, 1, 44, 44, 1, 42, 44, 1,
   39, 47, 1, 42, 44, 1, 44, 42, 1, 44, 42, 1, 44, 42, 1, 44, 42, 2, 45, 42, 1, 38, 46, 1, 42, 43,
   2, 48, 41, 1, 42, 43, 1, 45, 42, 1, 43, 43, 1, 43, 43, 1, 43, 43, 1, 43, 43, 1, 43, 43, 1, 38,
   44, 2, 26, 48, 3, 25, 47, 5, 18, 50, 7, 14, 51, 9, 13]
theorem n28b1_1 : Row (2 * 28 - 1) 145 (1 * ((28 - 1) * (3 * 28 + 2))) n28b1G n28b1A1 n28b1Q1 := by
  decide +kernel
theorem n28b1_s1 : 2 * (∑ i ∈ range 145, per 145 n28b1A1 i) + 1 ≤ (2 * 28 ^ 2 - 1) * 145 * 1 := by
  decide +kernel

theorem case_n28b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 28 (t * ((28 - 1) * (3 * 28 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 28 145 1 1 (by norm_num) (by norm_num) (by norm_num) n28b1_1 n28b1_1
      (Nat.le_of_succ_le n28b1_s1) n28b1_s1 c

/-! ### r = 29, period 151 -/
def n29b1G : List ℕ :=
  [42, 15, 15, 42, 15, 14, 43, 14, 12, 45, 12, 12, 45, 12, 4, 48, 9, 3, 48, 9, 7, 46, 11, 6, 45,
   12, 5, 45, 12, 8, 44, 13, 11, 43, 14, 14, 41, 16, 13, 41, 16, 15, 40, 17, 17, 39, 18, 19, 38,
   19, 21, 36, 21, 21, 34, 23, 17, 34, 23, 16, 33, 24, 15, 32, 25, 14, 31, 26, 13, 30, 27, 12, 27,
   30, 4, 28, 28, 4, 30, 27, 12, 27, 30, 13, 26, 31, 14, 25, 32, 15, 24, 33, 16, 23, 34, 17, 23,
   34, 21, 21, 36, 21, 19, 38, 19, 18, 39, 17, 17, 40, 15, 16, 41, 13, 16, 41, 14, 14, 43, 11, 13,
   44, 8, 12, 45, 5, 12, 45, 6, 11, 46, 7, 9, 48, 3, 9, 48, 4, 12, 45, 12, 12, 45, 12, 14, 43, 14,
   15, 42, 15, 15]
def n29b1A1 : List ℕ :=
  [2221, 162, 120, 2218, 207, 81, 2210, 253, 48, 2195, 298, 24, 2172, 345, 4, 2144, 389, 3, 2101,
   432, 7, 2054, 476, 6, 2011, 520, 5, 1968, 563, 8, 1922, 606, 11, 1876, 649, 14, 1830, 693, 13,
   1787, 736, 15, 1742, 779, 17, 1697, 822, 19, 1652, 865, 21, 1607, 909, 21, 1563, 954, 17, 1522,
   998, 16, 1479, 1042, 15, 1436, 1086, 14, 1393, 1130, 13, 1350, 1174, 12, 1307, 1222, 4, 1267,
   1267, 4, 1222, 1307, 12, 1174, 1350, 13, 1130, 1393, 14, 1086, 1436, 15, 1042, 1479, 16, 998,
   1522, 17, 954, 1563, 21, 909, 1607, 21, 865, 1652, 19, 822, 1697, 17, 779, 1742, 15, 736, 1787,
   13, 693, 1830, 14, 649, 1876, 11, 606, 1922, 8, 563, 1968, 5, 520, 2011, 6, 476, 2054, 7, 432,
   2101, 3, 389, 2144, 4, 345, 2172, 24, 298, 2195, 48, 253, 2210, 81, 207, 2218, 120, 162]
def n29b1Q1 : List ℕ :=
  [53, 11, 8, 53, 14, 6, 52, 19, 4, 49, 25, 2, 49, 29, 1, 45, 44, 1, 44, 48, 1, 45, 44, 1, 45, 44,
   1, 44, 47, 1, 44, 47, 1, 44, 47, 1, 45, 44, 1, 44, 46, 1, 44, 46, 1, 44, 46, 1, 44, 46, 1, 45,
   44, 1, 46, 42, 1, 45, 44, 1, 45, 44, 1, 45, 44, 1, 45, 44, 1, 45, 44, 1, 49, 41, 1, 46, 46, 1,
   41, 49, 1, 44, 45, 1, 44, 45, 1, 44, 45, 1, 44, 45, 1, 44, 45, 1, 42, 46, 1, 44, 45, 1, 46, 44,
   1, 46, 44, 1, 46, 44, 1, 46, 44, 1, 44, 45, 1, 47, 44, 1, 47, 44, 1, 47, 44, 1, 44, 45, 1, 44,
   45, 1, 48, 44, 1, 44, 45, 1, 29, 49, 2, 25, 49, 4, 19, 52, 6, 14, 53, 8, 11]
theorem n29b1_1 : Row (2 * 29 - 1) 151 (1 * ((29 - 1) * (3 * 29 + 2))) n29b1G n29b1A1 n29b1Q1 := by
  decide +kernel
theorem n29b1_s1 : 2 * (∑ i ∈ range 151, per 151 n29b1A1 i) + 1 ≤ (2 * 29 ^ 2 - 1) * 151 * 1 := by
  decide +kernel

theorem case_n29b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 29 (t * ((29 - 1) * (3 * 29 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 29 151 1 1 (by norm_num) (by norm_num) (by norm_num) n29b1_1 n29b1_1
      (Nat.le_of_succ_le n29b1_s1) n29b1_s1 c

/-! ### r = 30, period 157 -/
def n30b1G : List ℕ :=
  [41, 18, 16, 43, 16, 14, 45, 14, 12, 46, 13, 7, 51, 8, 5, 51, 8, 9, 49, 10, 7, 48, 11, 5, 48,
   11, 8, 46, 13, 6, 45, 14, 4, 44, 15, 2, 44, 15, 4, 44, 15, 10, 41, 18, 8, 41, 18, 10, 41, 18,
   16, 36, 23, 9, 39, 20, 15, 37, 22, 17, 36, 23, 19, 35, 24, 21, 32, 27, 17, 33, 26, 19, 30, 29,
   15, 30, 29, 13, 29, 29, 13, 29, 30, 15, 29, 30, 19, 26, 33, 17, 27, 32, 21, 24, 35, 19, 23, 36,
   17, 22, 37, 15, 20, 39, 9, 23, 36, 16, 18, 41, 10, 18, 41, 8, 18, 41, 10, 15, 44, 4, 15, 44, 2,
   15, 44, 4, 14, 45, 6, 13, 46, 8, 11, 48, 5, 11, 48, 7, 10, 49, 9, 8, 51, 5, 8, 51, 7, 13, 46,
   12, 14, 45, 14, 16, 43, 16, 18]
def n30b1A1 : List ℕ :=
  [2403, 162, 112, 2401, 211, 70, 2392, 260, 35, 2376, 309, 7, 2353, 355, 5, 2309, 400, 9, 2260,
   446, 7, 2216, 492, 5, 2172, 537, 8, 2124, 583, 6, 2080, 629, 4, 2036, 675, 2, 1992, 720, 4,
   1945, 764, 10, 1895, 810, 8, 1851, 855, 10, 1804, 898, 16, 1755, 946, 9, 1714, 989, 15, 1665,
   1033, 17, 1619, 1077, 19, 1573, 1121, 21, 1527, 1168, 17, 1484, 1212, 19, 1438, 1259, 15, 1395,
   1305, 13, 1351, 1351, 13, 1305, 1395, 15, 1259, 1438, 19, 1212, 1484, 17, 1168, 1527, 21, 1121,
   1573, 19, 1077, 1619, 17, 1033, 1665, 15, 989, 1714, 9, 946, 1755, 16, 898, 1804, 10, 855,
   1851, 8, 810, 1895, 10, 764, 1945, 4, 720, 1992, 2, 675, 2036, 4, 629, 2080, 6, 583, 2124, 8,
   537, 2172, 5, 492, 2216, 7, 446, 2260, 9, 400, 2309, 5, 355, 2353, 7, 309, 2376, 35, 260, 2392,
   70, 211, 2401, 112, 162]
def n30b1Q1 : List ℕ :=
  [59, 9, 7, 56, 14, 5, 54, 19, 3, 52, 24, 1, 47, 45, 1, 46, 50, 1, 47, 45, 1, 47, 45, 1, 46, 49,
   1, 47, 45, 1, 47, 45, 1, 47, 45, 1, 46, 48, 1, 45, 51, 1, 47, 45, 1, 46, 48, 1, 44, 50, 1, 49,
   42, 1, 44, 50, 1, 45, 47, 1, 45, 47, 1, 45, 47, 1, 48, 44, 1, 45, 47, 1, 48, 44, 1, 47, 45, 1,
   47, 47, 1, 45, 47, 1, 44, 48, 1, 47, 45, 1, 44, 48, 1, 47, 45, 1, 47, 45, 1, 47, 45, 1, 50, 44,
   1, 42, 49, 1, 50, 44, 1, 48, 46, 1, 45, 47, 1, 51, 45, 1, 48, 46, 1, 45, 47, 1, 45, 47, 1, 45,
   47, 1, 49, 46, 1, 45, 47, 1, 45, 47, 1, 50, 46, 1, 45, 47, 1, 24, 52, 3, 19, 54, 5, 14, 56, 7,
   9]
theorem n30b1_1 : Row (2 * 30 - 1) 157 (1 * ((30 - 1) * (3 * 30 + 2))) n30b1G n30b1A1 n30b1Q1 := by
  decide +kernel
theorem n30b1_s1 : 2 * (∑ i ∈ range 157, per 157 n30b1A1 i) + 1 ≤ (2 * 30 ^ 2 - 1) * 157 * 1 := by
  decide +kernel

theorem case_n30b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 30 (t * ((30 - 1) * (3 * 30 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 30 157 1 1 (by norm_num) (by norm_num) (by norm_num) n30b1_1 n30b1_1
      (Nat.le_of_succ_le n30b1_s1) n30b1_s1 c

/-! ### r = 31, period 157 -/
def n31b1G : List ℕ :=
  [43, 18, 19, 42, 19, 16, 45, 16, 15, 45, 16, 15, 46, 15, 17, 44, 17, 6, 51, 10, 10, 48, 13, 4,
   48, 13, 3, 47, 14, 2, 47, 14, 5, 46, 15, 8, 43, 18, 3, 43, 18, 2, 44, 17, 8, 42, 19, 10, 41,
   20, 12, 40, 21, 14, 38, 23, 13, 37, 24, 12, 36, 25, 11, 36, 25, 13, 34, 27, 12, 36, 25, 20, 32,
   29, 19, 31, 30, 18, 30, 30, 18, 30, 31, 19, 29, 32, 20, 25, 36, 12, 27, 34, 13, 25, 36, 11, 25,
   36, 12, 24, 37, 13, 23, 38, 14, 21, 40, 12, 20, 41, 10, 19, 42, 8, 17, 44, 2, 18, 43, 3, 18,
   43, 8, 15, 46, 5, 14, 47, 2, 14, 47, 3, 13, 48, 4, 13, 48, 10, 10, 51, 6, 17, 44, 17, 15, 46,
   15, 16, 45, 15, 16, 45, 16, 19, 42, 19, 18]
def n31b1A1 : List ℕ :=
  [2476, 216, 170, 2473, 266, 125, 2467, 313, 90, 2453, 362, 58, 2434, 411, 33, 2408, 464, 6,
   2381, 510, 10, 2331, 558, 4, 2289, 605, 3, 2243, 652, 2, 2197, 698, 5, 2148, 744, 8, 2099, 792,
   3, 2056, 839, 2, 2010, 884, 8, 1959, 930, 10, 1911, 976, 12, 1863, 1022, 14, 1815, 1069, 13,
   1769, 1116, 12, 1723, 1163, 11, 1677, 1209, 13, 1629, 1256, 12, 1583, 1299, 20, 1532, 1346, 19,
   1486, 1393, 18, 1440, 1440, 18, 1393, 1486, 19, 1346, 1532, 20, 1299, 1583, 12, 1256, 1629, 13,
   1209, 1677, 11, 1163, 1723, 12, 1116, 1769, 13, 1069, 1815, 14, 1022, 1863, 12, 976, 1911, 10,
   930, 1959, 8, 884, 2010, 2, 839, 2056, 3, 792, 2099, 8, 744, 2148, 5, 698, 2197, 2, 652, 2243,
   3, 605, 2289, 4, 558, 2331, 10, 510, 2381, 6, 464, 2408, 33, 411, 2434, 58, 362, 2453, 90, 313,
   2467, 125, 266, 2473, 170, 216]
def n31b1Q1 : List ℕ :=
  [58, 12, 9, 59, 14, 8, 55, 20, 6, 55, 23, 4, 53, 28, 2, 55, 28, 1, 47, 51, 1, 49, 43, 1, 48, 47,
   1, 48, 47, 1, 47, 50, 1, 47, 50, 1, 49, 44, 1, 48, 47, 1, 46, 52, 1, 47, 49, 1, 47, 49, 1, 47,
   49, 1, 48, 47, 1, 48, 47, 1, 48, 47, 1, 47, 49, 1, 48, 47, 1, 44, 52, 1, 48, 47, 1, 48, 47, 1,
   48, 48, 1, 47, 48, 1, 47, 48, 1, 52, 44, 1, 47, 48, 1, 49, 47, 1, 47, 48, 1, 47, 48, 1, 47, 48,
   1, 49, 47, 1, 49, 47, 1, 49, 47, 1, 52, 46, 1, 47, 48, 1, 44, 49, 1, 50, 47, 1, 50, 47, 1, 47,
   48, 1, 47, 48, 1, 43, 49, 1, 51, 47, 1, 28, 55, 2, 28, 53, 4, 23, 55, 6, 20, 55, 8, 14, 59, 9,
   12]
theorem n31b1_1 : Row (2 * 31 - 1) 157 (1 * ((31 - 1) * (3 * 31 + 2))) n31b1G n31b1A1 n31b1Q1 := by
  decide +kernel
theorem n31b1_s1 : 2 * (∑ i ∈ range 157, per 157 n31b1A1 i) + 1 ≤ (2 * 31 ^ 2 - 1) * 157 * 1 := by
  decide +kernel

theorem case_n31b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 31 (t * ((31 - 1) * (3 * 31 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 31 157 1 1 (by norm_num) (by norm_num) (by norm_num) n31b1_1 n31b1_1
      (Nat.le_of_succ_le n31b1_s1) n31b1_s1 c

/-! ### r = 32, period 169 -/
def n32b1G : List ℕ :=
  [48, 15, 14, 49, 14, 15, 48, 15, 13, 50, 13, 12, 51, 12, 7, 53, 10, 7, 53, 10, 5, 52, 11, 3, 51,
   12, 1, 51, 12, 4, 50, 13, 7, 48, 15, 5, 47, 16, 3, 47, 16, 5, 47, 16, 11, 45, 18, 13, 43, 20,
   11, 44, 19, 17, 42, 21, 20, 41, 22, 22, 38, 25, 17, 39, 24, 19, 38, 25, 21, 37, 26, 23, 36, 27,
   25, 33, 30, 21, 31, 32, 13, 29, 34, 2, 31, 31, 2, 34, 29, 13, 32, 31, 21, 30, 33, 25, 27, 36,
   23, 26, 37, 21, 25, 38, 19, 24, 39, 17, 25, 38, 22, 22, 41, 20, 21, 42, 17, 19, 44, 11, 20, 43,
   13, 18, 45, 11, 16, 47, 5, 16, 47, 3, 16, 47, 5, 15, 48, 7, 13, 50, 4, 12, 51, 1, 12, 51, 3,
   11, 52, 5, 10, 53, 7, 10, 53, 7, 12, 51, 12, 13, 50, 13, 15, 48, 15, 14, 49, 14, 15]
def n32b1A1 : List ℕ :=
  [2727, 184, 140, 2724, 230, 101, 2714, 280, 63, 2700, 329, 35, 2677, 379, 14, 2647, 427, 7,
   2605, 476, 5, 2558, 525, 3, 2511, 574, 1, 2464, 622, 4, 2413, 670, 7, 2362, 719, 5, 2315, 768,
   3, 2268, 816, 5, 2218, 863, 11, 2165, 911, 13, 2115, 960, 11, 2068, 1006, 17, 2016, 1053, 20,
   1966, 1100, 22, 1917, 1150, 17, 1872, 1197, 19, 1823, 1244, 21, 1774, 1291, 23, 1725, 1338, 25,
   1676, 1388, 21, 1630, 1440, 13, 1586, 1494, 2, 1543, 1543, 2, 1494, 1586, 13, 1440, 1630, 21,
   1388, 1676, 25, 1338, 1725, 23, 1291, 1774, 21, 1244, 1823, 19, 1197, 1872, 17, 1150, 1917, 22,
   1100, 1966, 20, 1053, 2016, 17, 1006, 2068, 11, 960, 2115, 13, 911, 2165, 11, 863, 2218, 5,
   816, 2268, 3, 768, 2315, 5, 719, 2362, 7, 670, 2413, 4, 622, 2464, 1, 574, 2511, 3, 525, 2558,
   5, 476, 2605, 7, 427, 2647, 14, 379, 2677, 35, 329, 2700, 63, 280, 2714, 101, 230, 2724, 140,
   184]
def n32b1Q1 : List ℕ :=
  [57, 13, 10, 56, 17, 7, 57, 19, 5, 54, 26, 3, 53, 32, 2, 50, 43, 1, 50, 48, 1, 50, 48, 1, 50,
   48, 1, 49, 52, 1, 49, 52, 1, 50, 48, 1, 50, 48, 1, 49, 51, 1, 48, 54, 1, 49, 51, 1, 50, 48, 1,
   47, 53, 1, 48, 51, 1, 48, 50, 1, 51, 46, 1, 48, 50, 1, 48, 50, 1, 48, 50, 1, 48, 50, 1, 51, 47,
   1, 53, 45, 1, 55, 44, 1, 50, 50, 1, 44, 55, 1, 45, 53, 1, 47, 51, 1, 50, 48, 1, 50, 48, 1, 50,
   48, 1, 50, 48, 1, 46, 51, 1, 50, 48, 1, 51, 48, 1, 53, 47, 1, 48, 50, 1, 51, 49, 1, 54, 48, 1,
   51, 49, 1, 48, 50, 1, 48, 50, 1, 52, 49, 1, 52, 49, 1, 48, 50, 1, 48, 50, 1, 48, 50, 1, 43, 50,
   2, 32, 53, 3, 26, 54, 5, 19, 57, 7, 17, 56, 10, 13]
theorem n32b1_1 : Row (2 * 32 - 1) 169 (1 * ((32 - 1) * (3 * 32 + 2))) n32b1G n32b1A1 n32b1Q1 := by
  decide +kernel
theorem n32b1_s1 : 2 * (∑ i ∈ range 169, per 169 n32b1A1 i) + 1 ≤ (2 * 32 ^ 2 - 1) * 169 * 1 := by
  decide +kernel

theorem case_n32b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 32 (t * ((32 - 1) * (3 * 32 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 32 169 1 1 (by norm_num) (by norm_num) (by norm_num) n32b1_1 n32b1_1
      (Nat.le_of_succ_le n32b1_s1) n32b1_s1 c

/-! ### r = 33, period 157 -/
def n33b1G : List ℕ :=
  [45, 20, 20, 45, 20, 22, 43, 22, 22, 43, 22, 22, 43, 22, 20, 45, 20, 22, 43, 22, 19, 45, 20, 18,
   45, 20, 16, 49, 16, 15, 49, 16, 18, 47, 18, 17, 45, 20, 12, 46, 19, 14, 45, 20, 16, 44, 21, 18,
   43, 22, 20, 40, 25, 16, 40, 25, 15, 39, 26, 14, 38, 27, 13, 37, 28, 12, 36, 29, 11, 37, 28, 15,
   33, 32, 10, 31, 34, 2, 32, 32, 2, 34, 31, 10, 32, 33, 15, 28, 37, 11, 29, 36, 12, 28, 37, 13,
   27, 38, 14, 26, 39, 15, 25, 40, 16, 25, 40, 20, 22, 43, 18, 21, 44, 16, 20, 45, 14, 19, 46, 12,
   20, 45, 17, 18, 47, 18, 16, 49, 15, 16, 49, 16, 20, 45, 18, 20, 45, 19, 22, 43, 22, 20, 45, 20,
   22, 43, 22, 22, 43, 22, 22, 43, 22, 20, 45, 20, 20]
def n33b1A1 : List ℕ :=
  [2651, 320, 277, 2649, 365, 237, 2641, 416, 194, 2631, 469, 154, 2616, 523, 117, 2598, 575, 88,
   2573, 631, 57, 2547, 685, 35, 2514, 739, 16, 2478, 789, 15, 2429, 838, 18, 2377, 888, 17, 2328,
   939, 12, 2282, 988, 14, 2231, 1037, 16, 2180, 1086, 18, 2129, 1135, 20, 2078, 1186, 16, 2031,
   1236, 15, 1982, 1286, 14, 1933, 1336, 13, 1884, 1386, 12, 1835, 1436, 11, 1786, 1484, 15, 1734,
   1536, 10, 1687, 1590, 2, 1641, 1641, 2, 1590, 1687, 10, 1536, 1734, 15, 1484, 1786, 11, 1436,
   1835, 12, 1386, 1884, 13, 1336, 1933, 14, 1286, 1982, 15, 1236, 2031, 16, 1186, 2078, 20, 1135,
   2129, 18, 1086, 2180, 16, 1037, 2231, 14, 988, 2282, 12, 939, 2328, 17, 888, 2377, 18, 838,
   2429, 15, 789, 2478, 16, 739, 2514, 35, 685, 2547, 57, 631, 2573, 88, 575, 2598, 117, 523,
   2616, 154, 469, 2631, 194, 416, 2641, 237, 365, 2649, 277, 320]
def n33b1Q1 : List ℕ :=
  [59, 16, 14, 59, 19, 11, 62, 19, 9, 62, 22, 7, 61, 24, 6, 58, 29, 4, 60, 29, 3, 57, 35, 2, 56,
   37, 1, 51, 50, 1, 50, 53, 1, 51, 50, 1, 52, 47, 1, 50, 52, 1, 50, 52, 1, 50, 52, 1, 50, 52, 1,
   52, 48, 1, 51, 50, 1, 51, 50, 1, 51, 50, 1, 51, 50, 1, 51, 50, 1, 49, 53, 1, 53, 48, 1, 55, 47,
   1, 52, 52, 1, 47, 55, 1, 48, 53, 1, 53, 49, 1, 50, 51, 1, 50, 51, 1, 50, 51, 1, 50, 51, 1, 50,
   51, 1, 48, 52, 1, 52, 50, 1, 52, 50, 1, 52, 50, 1, 52, 50, 1, 47, 52, 1, 50, 51, 1, 53, 50, 1,
   50, 51, 1, 37, 56, 2, 35, 57, 3, 29, 60, 4, 29, 58, 6, 24, 61, 7, 22, 62, 9, 19, 62, 11, 19,
   59, 14, 16]
theorem n33b1_1 : Row (2 * 33 - 1) 157 (1 * ((33 - 1) * (3 * 33 + 2))) n33b1G n33b1A1 n33b1Q1 := by
  decide +kernel
theorem n33b1_s1 : 2 * (∑ i ∈ range 157, per 157 n33b1A1 i) + 1 ≤ (2 * 33 ^ 2 - 1) * 157 * 1 := by
  decide +kernel

theorem case_n33b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 33 (t * ((33 - 1) * (3 * 33 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 33 157 1 1 (by norm_num) (by norm_num) (by norm_num) n33b1_1 n33b1_1
      (Nat.le_of_succ_le n33b1_s1) n33b1_s1 c

/-! ### r = 34, period 169 -/
def n34b1G : List ℕ :=
  [47, 20, 23, 44, 23, 22, 45, 22, 18, 49, 18, 19, 47, 20, 18, 49, 18, 13, 54, 13, 10, 53, 14, 14,
   53, 14, 12, 52, 15, 10, 53, 14, 17, 50, 17, 15, 50, 17, 17, 49, 18, 19, 48, 19, 22, 44, 23, 14,
   47, 20, 20, 45, 22, 23, 44, 23, 25, 41, 26, 20, 42, 25, 22, 41, 26, 24, 40, 27, 26, 39, 28, 28,
   38, 29, 30, 34, 33, 22, 33, 34, 14, 31, 36, 3, 33, 33, 3, 36, 31, 14, 34, 33, 22, 33, 34, 30,
   29, 38, 28, 28, 39, 26, 27, 40, 24, 26, 41, 22, 25, 42, 20, 26, 41, 25, 23, 44, 23, 22, 45, 20,
   20, 47, 14, 23, 44, 22, 19, 48, 19, 18, 49, 17, 17, 50, 15, 17, 50, 17, 14, 53, 10, 15, 52, 12,
   14, 53, 14, 14, 53, 10, 13, 54, 13, 18, 49, 18, 20, 47, 19, 18, 49, 18, 22, 45, 22, 23, 44, 23,
   20]
def n34b1A1 : List ℕ :=
  [2945, 275, 226, 2941, 332, 174, 2934, 390, 126, 2923, 443, 91, 2903, 500, 54, 2881, 556, 26,
   2852, 607, 20, 2807, 658, 14, 2761, 710, 12, 2711, 762, 10, 2661, 812, 17, 2604, 864, 15, 2554,
   915, 17, 2501, 966, 19, 2448, 1016, 22, 2395, 1070, 14, 2349, 1119, 20, 2294, 1169, 23, 2241,
   1219, 25, 2189, 1272, 20, 2141, 1322, 22, 2089, 1372, 24, 2037, 1422, 26, 1985, 1472, 28, 1933,
   1522, 30, 1881, 1577, 22, 1834, 1632, 14, 1787, 1689, 3, 1741, 1741, 3, 1689, 1787, 14, 1632,
   1834, 22, 1577, 1881, 30, 1522, 1933, 28, 1472, 1985, 26, 1422, 2037, 24, 1372, 2089, 22, 1322,
   2141, 20, 1272, 2189, 25, 1219, 2241, 23, 1169, 2294, 20, 1119, 2349, 14, 1070, 2395, 22, 1016,
   2448, 19, 966, 2501, 17, 915, 2554, 15, 864, 2604, 17, 812, 2661, 10, 762, 2711, 12, 710, 2761,
   14, 658, 2807, 20, 607, 2852, 26, 556, 2881, 54, 500, 2903, 91, 443, 2923, 126, 390, 2934, 174,
   332, 2941, 226, 275]
def n34b1Q1 : List ℕ :=
  [63, 14, 10, 67, 15, 8, 66, 18, 7, 60, 25, 5, 62, 25, 3, 59, 31, 2, 53, 47, 2, 53, 47, 1, 53,
   51, 1, 53, 51, 1, 51, 58, 1, 53, 51, 1, 52, 54, 1, 52, 54, 1, 51, 54, 1, 55, 47, 1, 50, 56, 1,
   51, 54, 1, 51, 53, 1, 54, 49, 1, 51, 53, 1, 51, 53, 1, 51, 53, 1, 51, 53, 1, 51, 53, 1, 56, 48,
   1, 56, 48, 1, 58, 47, 1, 53, 53, 1, 47, 58, 1, 48, 56, 1, 48, 56, 1, 53, 51, 1, 53, 51, 1, 53,
   51, 1, 53, 51, 1, 53, 51, 1, 49, 54, 1, 53, 51, 1, 54, 51, 1, 56, 50, 1, 47, 55, 1, 54, 51, 1,
   54, 52, 1, 54, 52, 1, 51, 53, 1, 58, 51, 1, 51, 53, 1, 51, 53, 1, 47, 53, 2, 47, 53, 2, 31, 59,
   3, 25, 62, 5, 25, 60, 7, 18, 66, 8, 15, 67, 10, 14]
theorem n34b1_1 : Row (2 * 34 - 1) 169 (1 * ((34 - 1) * (3 * 34 + 2))) n34b1G n34b1A1 n34b1Q1 := by
  decide +kernel
theorem n34b1_s1 : 2 * (∑ i ∈ range 169, per 169 n34b1A1 i) + 1 ≤ (2 * 34 ^ 2 - 1) * 169 * 1 := by
  decide +kernel

theorem case_n34b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 34 (t * ((34 - 1) * (3 * 34 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 34 169 1 1 (by norm_num) (by norm_num) (by norm_num) n34b1_1 n34b1_1
      (Nat.le_of_succ_le n34b1_s1) n34b1_s1 c

/-! ### r = 35, period 169 -/
def n35b1G : List ℕ :=
  [43, 26, 22, 47, 22, 23, 46, 23, 23, 46, 23, 24, 45, 24, 20, 49, 20, 17, 49, 20, 20, 49, 20, 17,
   52, 17, 8, 54, 15, 11, 53, 16, 14, 50, 19, 9, 49, 20, 4, 49, 20, 3, 48, 21, 2, 49, 20, 8, 47,
   22, 10, 46, 23, 12, 45, 24, 14, 43, 26, 13, 42, 27, 12, 41, 28, 11, 40, 29, 10, 39, 30, 9, 38,
   31, 8, 40, 29, 8, 35, 34, 11, 33, 36, 3, 34, 34, 3, 36, 33, 11, 34, 35, 8, 29, 40, 8, 31, 38,
   9, 30, 39, 10, 29, 40, 11, 28, 41, 12, 27, 42, 13, 26, 43, 14, 24, 45, 12, 23, 46, 10, 22, 47,
   8, 20, 49, 2, 21, 48, 3, 20, 49, 4, 20, 49, 9, 19, 50, 14, 16, 53, 11, 15, 54, 8, 17, 52, 17,
   20, 49, 20, 20, 49, 17, 20, 49, 20, 24, 45, 24, 23, 46, 23, 23, 46, 23, 22, 47, 22, 26]
def n35b1A1 : List ℕ :=
  [3039, 335, 277, 3039, 387, 230, 3031, 443, 184, 3019, 501, 140, 3003, 562, 97, 2984, 618, 67,
   2957, 675, 40, 2925, 733, 17, 2889, 788, 8, 2843, 840, 11, 2788, 892, 14, 2733, 946, 9, 2684,
   1000, 4, 2635, 1053, 3, 2583, 1106, 2, 2531, 1157, 8, 2474, 1209, 10, 2420, 1261, 12, 2366,
   1313, 14, 2312, 1366, 13, 2260, 1419, 12, 2208, 1472, 11, 2156, 1525, 10, 2104, 1578, 9, 2052,
   1631, 8, 2000, 1680, 16, 1944, 1734, 11, 1894, 1791, 3, 1845, 1845, 3, 1791, 1894, 11, 1734,
   1944, 16, 1680, 2000, 8, 1631, 2052, 9, 1578, 2104, 10, 1525, 2156, 11, 1472, 2208, 12, 1419,
   2260, 13, 1366, 2312, 14, 1313, 2366, 12, 1261, 2420, 10, 1209, 2474, 8, 1157, 2531, 2, 1106,
   2583, 3, 1053, 2635, 4, 1000, 2684, 9, 946, 2733, 14, 892, 2788, 11, 840, 2843, 8, 788, 2889,
   17, 733, 2925, 40, 675, 2957, 67, 618, 2984, 97, 562, 3003, 140, 501, 3019, 184, 443, 3031,
   230, 387, 3039, 277, 335]
def n35b1Q1 : List ℕ :=
  [71, 13, 13, 65, 18, 10, 66, 20, 8, 66, 22, 6, 67, 24, 5, 61, 31, 4, 61, 34, 2, 60, 37, 1, 56,
   47, 1, 53, 56, 1, 53, 56, 1, 55, 50, 1, 55, 50, 1, 54, 53, 1, 54, 53, 1, 52, 58, 1, 53, 55, 1,
   53, 55, 1, 53, 55, 1, 54, 53, 1, 54, 53, 1, 54, 53, 1, 54, 53, 1, 54, 53, 1, 54, 53, 1, 50, 58,
   2, 56, 51, 1, 58, 50, 1, 55, 55, 1, 50, 58, 1, 51, 56, 2, 58, 50, 1, 53, 54, 1, 53, 54, 1, 53,
   54, 1, 53, 54, 1, 53, 54, 1, 53, 54, 1, 55, 53, 1, 55, 53, 1, 55, 53, 1, 58, 52, 1, 53, 54, 1,
   53, 54, 1, 50, 55, 1, 50, 55, 1, 56, 53, 1, 56, 53, 1, 47, 56, 1, 37, 60, 2, 34, 61, 4, 31, 61,
   5, 24, 67, 6, 22, 66, 8, 20, 66, 10, 18, 65, 13, 13]
theorem n35b1_1 : Row (2 * 35 - 1) 169 (1 * ((35 - 1) * (3 * 35 + 2))) n35b1G n35b1A1 n35b1Q1 := by
  decide +kernel
theorem n35b1_s1 : 2 * (∑ i ∈ range 169, per 169 n35b1A1 i) + 1 ≤ (2 * 35 ^ 2 - 1) * 169 * 1 := by
  decide +kernel

theorem case_n35b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 35 (t * ((35 - 1) * (3 * 35 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 35 169 1 1 (by norm_num) (by norm_num) (by norm_num) n35b1_1 n35b1_1
      (Nat.le_of_succ_le n35b1_s1) n35b1_s1 c

/-! ### r = 36, period 187 -/
def n36b1G : List ℕ :=
  [53, 18, 18, 53, 18, 19, 52, 19, 18, 53, 18, 16, 55, 16, 11, 57, 14, 11, 60, 11, 9, 59, 12, 7,
   58, 13, 5, 58, 13, 8, 56, 15, 6, 55, 16, 4, 56, 15, 11, 54, 17, 13, 53, 18, 15, 52, 19, 17, 51,
   20, 19, 49, 22, 17, 48, 23, 15, 49, 22, 21, 44, 27, 13, 47, 24, 19, 45, 26, 21, 44, 27, 23, 43,
   28, 25, 42, 29, 27, 41, 30, 29, 40, 31, 31, 36, 35, 23, 35, 36, 15, 33, 38, 4, 35, 35, 4, 38,
   33, 15, 36, 35, 23, 35, 36, 31, 31, 40, 29, 30, 41, 27, 29, 42, 25, 28, 43, 23, 27, 44, 21, 26,
   45, 19, 24, 47, 13, 27, 44, 21, 22, 49, 15, 23, 48, 17, 22, 49, 19, 20, 51, 17, 19, 52, 15, 18,
   53, 13, 17, 54, 11, 15, 56, 4, 16, 55, 6, 15, 56, 8, 13, 58, 5, 13, 58, 7, 12, 59, 9, 11, 60,
   11, 14, 57, 11, 16, 55, 16, 18, 53, 18, 19, 52, 19, 18, 53, 18, 18]
def n36b1A1 : List ℕ :=
  [3417, 249, 198, 3414, 303, 150, 3405, 361, 103, 3392, 419, 63, 3372, 477, 31, 3345, 533, 11,
   3307, 588, 9, 3254, 643, 7, 3201, 698, 5, 3148, 752, 8, 3091, 807, 6, 3038, 862, 4, 2985, 915,
   11, 2925, 969, 13, 2869, 1023, 15, 2813, 1077, 17, 2757, 1131, 19, 2701, 1186, 17, 2648, 1241,
   15, 2595, 1293, 21, 2537, 1350, 13, 2488, 1402, 19, 2430, 1455, 21, 2375, 1508, 23, 2320, 1561,
   25, 2265, 1614, 27, 2210, 1667, 29, 2155, 1720, 31, 2100, 1778, 23, 2050, 1836, 15, 2000, 1896,
   4, 1951, 1951, 4, 1896, 2000, 15, 1836, 2050, 23, 1778, 2100, 31, 1720, 2155, 29, 1667, 2210,
   27, 1614, 2265, 25, 1561, 2320, 23, 1508, 2375, 21, 1455, 2430, 19, 1402, 2488, 13, 1350, 2537,
   21, 1293, 2595, 15, 1241, 2648, 17, 1186, 2701, 19, 1131, 2757, 17, 1077, 2813, 15, 1023, 2869,
   13, 969, 2925, 11, 915, 2985, 4, 862, 3038, 6, 807, 3091, 8, 752, 3148, 5, 698, 3201, 7, 643,
   3254, 9, 588, 3307, 11, 533, 3345, 31, 477, 3372, 63, 419, 3392, 103, 361, 3405, 150, 303,
   3414, 198, 249]
def n36b1Q1 : List ℕ :=
  [65, 14, 11, 65, 17, 8, 66, 19, 6, 64, 24, 4, 62, 30, 3, 59, 39, 1, 56, 54, 1, 56, 54, 1, 56,
   54, 1, 55, 58, 1, 56, 54, 1, 56, 54, 1, 54, 61, 1, 55, 57, 1, 55, 57, 1, 55, 57, 1, 55, 57, 1,
   56, 54, 1, 56, 54, 1, 53, 59, 1, 58, 50, 1, 53, 59, 1, 54, 56, 1, 54, 56, 1, 54, 56, 1, 54, 56,
   1, 54, 56, 1, 54, 56, 1, 59, 51, 1, 59, 51, 1, 61, 50, 1, 56, 56, 1, 50, 61, 1, 51, 59, 1, 51,
   59, 1, 56, 54, 1, 56, 54, 1, 56, 54, 1, 56, 54, 1, 56, 54, 1, 56, 54, 1, 59, 53, 1, 50, 58, 1,
   59, 53, 1, 54, 56, 1, 54, 56, 1, 57, 55, 1, 57, 55, 1, 57, 55, 1, 57, 55, 1, 61, 54, 1, 54, 56,
   1, 54, 56, 1, 58, 55, 1, 54, 56, 1, 54, 56, 1, 54, 56, 1, 39, 59, 3, 30, 62, 4, 24, 64, 6, 19,
   66, 8, 17, 65, 11, 14]
theorem n36b1_1 : Row (2 * 36 - 1) 187 (1 * ((36 - 1) * (3 * 36 + 2))) n36b1G n36b1A1 n36b1Q1 := by
  decide +kernel
theorem n36b1_s1 : 2 * (∑ i ∈ range 187, per 187 n36b1A1 i) + 1 ≤ (2 * 36 ^ 2 - 1) * 187 * 1 := by
  decide +kernel

theorem case_n36b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 36 (t * ((36 - 1) * (3 * 36 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 36 187 1 1 (by norm_num) (by norm_num) (by norm_num) n36b1_1 n36b1_1
      (Nat.le_of_succ_le n36b1_s1) n36b1_s1 c

/-! ### r = 37, period 193 -/
def n37b1G : List ℕ :=
  [53, 20, 20, 53, 20, 19, 54, 19, 17, 54, 19, 14, 57, 16, 12, 61, 12, 11, 61, 12, 4, 61, 12, 3,
   61, 12, 7, 60, 13, 11, 57, 16, 5, 57, 16, 4, 57, 16, 7, 56, 17, 10, 55, 18, 13, 52, 21, 8, 51,
   22, 3, 53, 20, 9, 51, 22, 11, 50, 23, 13, 49, 24, 15, 49, 24, 20, 48, 25, 25, 46, 27, 27, 43,
   30, 23, 43, 30, 22, 42, 31, 21, 44, 29, 29, 41, 32, 30, 36, 37, 19, 37, 36, 14, 35, 38, 6, 36,
   36, 6, 38, 35, 14, 36, 37, 19, 37, 36, 30, 32, 41, 29, 29, 44, 21, 31, 42, 22, 30, 43, 23, 30,
   43, 27, 27, 46, 25, 25, 48, 20, 24, 49, 15, 24, 49, 13, 23, 50, 11, 22, 51, 9, 20, 53, 3, 22,
   51, 8, 21, 52, 13, 18, 55, 10, 17, 56, 7, 16, 57, 4, 16, 57, 5, 16, 57, 11, 13, 60, 7, 12, 61,
   3, 12, 61, 4, 12, 61, 11, 12, 61, 12, 16, 57, 14, 19, 54, 17, 19, 54, 19, 20, 53, 20, 20]
def n37b1A1 : List ℕ :=
  [3625, 256, 200, 3622, 315, 147, 3614, 374, 100, 3600, 435, 56, 3581, 494, 24, 3552, 551, 11,
   3507, 608, 4, 3457, 664, 3, 3402, 719, 7, 3343, 774, 11, 3284, 831, 5, 3233, 887, 4, 3178, 942,
   7, 3120, 997, 10, 3062, 1052, 13, 3004, 1109, 8, 2952, 1166, 3, 2900, 1220, 9, 2840, 1275, 11,
   2783, 1330, 13, 2726, 1385, 15, 2669, 1439, 20, 2610, 1493, 25, 2551, 1548, 27, 2494, 1605, 23,
   2441, 1661, 22, 2386, 1717, 21, 2331, 1769, 29, 2271, 1824, 30, 2215, 1885, 19, 2165, 1943, 14,
   2112, 2003, 6, 2060, 2060, 6, 2003, 2112, 14, 1943, 2165, 19, 1885, 2215, 30, 1824, 2271, 29,
   1769, 2331, 21, 1717, 2386, 22, 1661, 2441, 23, 1605, 2494, 27, 1548, 2551, 25, 1493, 2610, 20,
   1439, 2669, 15, 1385, 2726, 13, 1330, 2783, 11, 1275, 2840, 9, 1220, 2900, 3, 1166, 2952, 8,
   1109, 3004, 13, 1052, 3062, 10, 997, 3120, 7, 942, 3178, 4, 887, 3233, 5, 831, 3284, 11, 774,
   3343, 7, 719, 3402, 3, 664, 3457, 4, 608, 3507, 11, 551, 3552, 24, 494, 3581, 56, 435, 3600,
   100, 374, 3614, 147, 315, 3622, 200, 256]
def n37b1Q1 : List ℕ :=
  [69, 13, 10, 69, 16, 8, 67, 20, 6, 67, 23, 4, 63, 31, 2, 59, 46, 1, 58, 51, 1, 57, 56, 1, 56,
   60, 1, 56, 60, 1, 58, 52, 1, 57, 56, 1, 56, 59, 1, 56, 59, 1, 56, 59, 1, 58, 53, 1, 58, 53, 1,
   55, 61, 1, 56, 58, 1, 56, 58, 1, 56, 58, 1, 55, 60, 1, 55, 60, 1, 56, 58, 1, 58, 54, 1, 57, 56,
   1, 57, 56, 1, 53, 61, 1, 56, 57, 1, 62, 51, 1, 59, 54, 1, 61, 53, 1, 58, 58, 1, 53, 61, 1, 54,
   59, 1, 51, 62, 1, 57, 56, 1, 61, 53, 1, 56, 57, 1, 56, 57, 1, 54, 58, 1, 58, 56, 1, 60, 55, 1,
   60, 55, 1, 58, 56, 1, 58, 56, 1, 58, 56, 1, 61, 55, 1, 53, 58, 1, 53, 58, 1, 59, 56, 1, 59, 56,
   1, 59, 56, 1, 56, 57, 1, 52, 58, 1, 60, 56, 1, 60, 56, 1, 56, 57, 1, 51, 58, 1, 46, 59, 2, 31,
   63, 4, 23, 67, 6, 20, 67, 8, 16, 69, 10, 13]
theorem n37b1_1 : Row (2 * 37 - 1) 193 (1 * ((37 - 1) * (3 * 37 + 2))) n37b1G n37b1A1 n37b1Q1 := by
  decide +kernel
theorem n37b1_s1 : 2 * (∑ i ∈ range 193, per 193 n37b1A1 i) + 1 ≤ (2 * 37 ^ 2 - 1) * 193 * 1 := by
  decide +kernel

theorem case_n37b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 37 (t * ((37 - 1) * (3 * 37 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 37 193 1 1 (by norm_num) (by norm_num) (by norm_num) n37b1_1 n37b1_1
      (Nat.le_of_succ_le n37b1_s1) n37b1_s1 c

/-! ### r = 38, period 181 -/
def n38b1G : List ℕ :=
  [49, 25, 25, 50, 25, 26, 49, 26, 24, 51, 24, 22, 53, 22, 23, 52, 23, 25, 50, 25, 27, 47, 28, 22,
   53, 22, 21, 52, 23, 18, 57, 18, 17, 57, 18, 19, 56, 19, 21, 54, 21, 19, 53, 22, 17, 52, 23, 15,
   51, 24, 13, 52, 23, 19, 48, 27, 14, 50, 25, 20, 48, 27, 22, 47, 28, 24, 46, 29, 26, 45, 30, 28,
   44, 31, 30, 43, 32, 32, 42, 33, 34, 37, 38, 24, 37, 38, 16, 35, 40, 5, 37, 37, 5, 40, 35, 16,
   38, 37, 24, 38, 37, 34, 33, 42, 32, 32, 43, 30, 31, 44, 28, 30, 45, 26, 29, 46, 24, 28, 47, 22,
   27, 48, 20, 25, 50, 14, 27, 48, 19, 23, 52, 13, 24, 51, 15, 23, 52, 17, 22, 53, 19, 21, 54, 21,
   19, 56, 19, 18, 57, 17, 18, 57, 18, 23, 52, 21, 22, 53, 22, 28, 47, 27, 25, 50, 25, 23, 52, 23,
   22, 53, 22, 24, 51, 24, 26, 49, 26, 25, 50, 25, 25]
def n38b1A1 : List ℕ :=
  [3526, 419, 364, 3524, 475, 312, 3517, 535, 261, 3507, 593, 217, 3492, 649, 181, 3470, 708, 145,
   3445, 771, 107, 3418, 840, 64, 3391, 901, 41, 3352, 964, 18, 3311, 1022, 17, 3254, 1079, 19,
   3195, 1136, 21, 3136, 1194, 19, 3080, 1252, 17, 3024, 1310, 15, 2968, 1368, 13, 2912, 1423, 19,
   2851, 1482, 14, 2797, 1537, 20, 2736, 1593, 22, 2678, 1649, 24, 2620, 1705, 26, 2562, 1761, 28,
   2504, 1817, 30, 2446, 1873, 32, 2388, 1929, 34, 2330, 1991, 24, 2278, 2052, 16, 2225, 2115, 5,
   2173, 2173, 5, 2115, 2225, 16, 2052, 2278, 24, 1991, 2330, 34, 1929, 2388, 32, 1873, 2446, 30,
   1817, 2504, 28, 1761, 2562, 26, 1705, 2620, 24, 1649, 2678, 22, 1593, 2736, 20, 1537, 2797, 14,
   1482, 2851, 19, 1423, 2912, 13, 1368, 2968, 15, 1310, 3024, 17, 1252, 3080, 19, 1194, 3136, 21,
   1136, 3195, 19, 1079, 3254, 17, 1022, 3311, 18, 964, 3352, 41, 901, 3391, 64, 840, 3418, 107,
   771, 3445, 145, 708, 3470, 181, 649, 3492, 217, 593, 3507, 261, 535, 3517, 312, 475, 3524, 364,
   419]
def n38b1Q1 : List ℕ :=
  [72, 17, 15, 71, 19, 12, 72, 21, 11, 69, 25, 10, 66, 30, 8, 67, 31, 6, 69, 31, 4, 73, 30, 3, 64,
   41, 2, 65, 42, 1, 59, 57, 1, 58, 60, 1, 58, 60, 1, 59, 57, 1, 59, 57, 1, 59, 57, 1, 59, 57, 1,
   56, 62, 1, 60, 55, 1, 56, 62, 1, 57, 59, 1, 57, 59, 1, 57, 59, 1, 57, 59, 1, 57, 59, 1, 57, 59,
   1, 57, 59, 1, 63, 53, 1, 62, 54, 1, 64, 53, 1, 59, 59, 1, 53, 64, 1, 54, 62, 1, 53, 63, 1, 59,
   57, 1, 59, 57, 1, 59, 57, 1, 59, 57, 1, 59, 57, 1, 59, 57, 1, 59, 57, 1, 62, 56, 1, 55, 60, 1,
   62, 56, 1, 57, 59, 1, 57, 59, 1, 57, 59, 1, 57, 59, 1, 60, 58, 1, 60, 58, 1, 57, 59, 1, 42, 65,
   2, 41, 64, 3, 30, 73, 4, 31, 69, 6, 31, 67, 8, 30, 66, 10, 25, 69, 11, 21, 72, 12, 19, 71, 15,
   17]
theorem n38b1_1 : Row (2 * 38 - 1) 181 (1 * ((38 - 1) * (3 * 38 + 2))) n38b1G n38b1A1 n38b1Q1 := by
  decide +kernel
theorem n38b1_s1 : 2 * (∑ i ∈ range 181, per 181 n38b1A1 i) + 1 ≤ (2 * 38 ^ 2 - 1) * 181 * 1 := by
  decide +kernel

theorem case_n38b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 38 (t * ((38 - 1) * (3 * 38 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 38 181 1 1 (by norm_num) (by norm_num) (by norm_num) n38b1_1 n38b1_1
      (Nat.le_of_succ_le n38b1_s1) n38b1_s1 c

/-! ### r = 39, period 205 -/
def n39b1G : List ℕ :=
  [57, 20, 20, 57, 20, 19, 58, 19, 17, 60, 17, 16, 61, 16, 15, 62, 15, 10, 64, 13, 7, 65, 12, 6,
   64, 13, 5, 64, 13, 9, 62, 15, 8, 60, 17, 2, 60, 17, 1, 60, 17, 4, 59, 18, 7, 59, 18, 14, 55,
   22, 9, 54, 23, 4, 56, 21, 10, 54, 23, 12, 53, 24, 14, 52, 25, 16, 52, 25, 21, 51, 26, 26, 49,
   28, 28, 46, 31, 24, 46, 31, 23, 45, 32, 22, 44, 33, 21, 46, 31, 29, 43, 34, 30, 39, 38, 23, 39,
   38, 18, 34, 43, 1, 38, 38, 1, 43, 34, 18, 38, 39, 23, 38, 39, 30, 34, 43, 29, 31, 46, 21, 33,
   44, 22, 32, 45, 23, 31, 46, 24, 31, 46, 28, 28, 49, 26, 26, 51, 21, 25, 52, 16, 25, 52, 14, 24,
   53, 12, 23, 54, 10, 21, 56, 4, 23, 54, 9, 22, 55, 14, 18, 59, 7, 18, 59, 4, 17, 60, 1, 17, 60,
   2, 17, 60, 8, 15, 62, 9, 13, 64, 5, 13, 64, 6, 12, 65, 7, 13, 64, 10, 15, 62, 15, 16, 61, 16,
   17, 60, 17, 19, 58, 19, 20, 57, 20, 20]
def n39b1A1 : List ℕ :=
  [4039, 277, 220, 4036, 337, 166, 4028, 398, 117, 4014, 458, 77, 3992, 519, 44, 3962, 580, 19,
   3925, 640, 7, 3876, 699, 6, 3818, 758, 5, 3760, 816, 9, 3698, 875, 8, 3640, 935, 2, 3586, 994,
   1, 3528, 1052, 4, 3467, 1110, 7, 3406, 1167, 14, 3342, 1227, 9, 3287, 1287, 4, 3232, 1344, 10,
   3169, 1402, 12, 3109, 1460, 14, 3049, 1518, 16, 2989, 1575, 21, 2927, 1632, 26, 2865, 1690, 28,
   2805, 1750, 24, 2749, 1809, 23, 2691, 1868, 22, 2633, 1927, 21, 2575, 1982, 29, 2512, 2040, 30,
   2453, 2102, 23, 2398, 2163, 18, 2342, 2231, 1, 2291, 2291, 1, 2231, 2342, 18, 2163, 2398, 23,
   2102, 2453, 30, 2040, 2512, 29, 1982, 2575, 21, 1927, 2633, 22, 1868, 2691, 23, 1809, 2749, 24,
   1750, 2805, 28, 1690, 2865, 26, 1632, 2927, 21, 1575, 2989, 16, 1518, 3049, 14, 1460, 3109, 12,
   1402, 3169, 10, 1344, 3232, 4, 1287, 3287, 9, 1227, 3342, 14, 1167, 3406, 7, 1110, 3467, 4,
   1052, 3528, 1, 994, 3586, 2, 935, 3640, 8, 875, 3698, 9, 816, 3760, 5, 758, 3818, 6, 699, 3876,
   7, 640, 3925, 19, 580, 3962, 44, 519, 3992, 77, 458, 4014, 117, 398, 4028, 166, 337, 4036, 220,
   277]
def n39b1Q1 : List ℕ :=
  [71, 14, 11, 71, 17, 9, 70, 21, 7, 67, 27, 5, 66, 33, 3, 64, 39, 2, 62, 50, 1, 60, 59, 1, 60,
   59, 1, 59, 63, 1, 60, 59, 1, 61, 55, 1, 60, 59, 1, 59, 62, 1, 59, 62, 1, 58, 65, 1, 61, 56, 1,
   61, 56, 1, 58, 64, 1, 59, 61, 1, 59, 61, 1, 59, 61, 1, 58, 63, 1, 58, 63, 1, 59, 61, 1, 61, 57,
   1, 60, 59, 1, 60, 59, 1, 60, 59, 1, 56, 64, 1, 59, 60, 1, 63, 56, 1, 62, 57, 1, 69, 52, 1, 61,
   61, 1, 52, 69, 1, 57, 62, 1, 56, 63, 1, 60, 59, 1, 64, 56, 1, 59, 60, 1, 59, 60, 1, 59, 60, 1,
   57, 61, 1, 61, 59, 1, 63, 58, 1, 63, 58, 1, 61, 59, 1, 61, 59, 1, 61, 59, 1, 64, 58, 1, 56, 61,
   1, 56, 61, 1, 65, 58, 1, 62, 59, 1, 62, 59, 1, 59, 60, 1, 55, 61, 1, 59, 60, 1, 63, 59, 1, 59,
   60, 1, 59, 60, 1, 50, 62, 2, 39, 64, 3, 33, 66, 5, 27, 67, 7, 21, 70, 9, 17, 71, 11, 14]
theorem n39b1_1 : Row (2 * 39 - 1) 205 (1 * ((39 - 1) * (3 * 39 + 2))) n39b1G n39b1A1 n39b1Q1 := by
  decide +kernel
theorem n39b1_s1 : 2 * (∑ i ∈ range 205, per 205 n39b1A1 i) + 1 ≤ (2 * 39 ^ 2 - 1) * 205 * 1 := by
  decide +kernel

theorem case_n39b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 39 (t * ((39 - 1) * (3 * 39 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 39 205 1 1 (by norm_num) (by norm_num) (by norm_num) n39b1_1 n39b1_1
      (Nat.le_of_succ_le n39b1_s1) n39b1_s1 c

/-! ### r = 40, period 211 -/
def n40b1G : List ℕ :=
  [62, 17, 18, 61, 18, 19, 60, 19, 19, 60, 19, 15, 63, 16, 14, 63, 16, 12, 66, 13, 11, 68, 11, 15,
   64, 15, 4, 65, 14, 2, 65, 14, 5, 64, 15, 8, 62, 17, 6, 61, 18, 4, 62, 17, 11, 60, 19, 13, 59,
   20, 15, 57, 22, 13, 56, 23, 11, 55, 24, 9, 54, 25, 7, 55, 24, 12, 51, 28, 7, 54, 25, 17, 49,
   30, 12, 51, 28, 18, 46, 33, 11, 49, 30, 16, 45, 34, 12, 44, 35, 8, 46, 33, 13, 42, 37, 9, 44,
   35, 14, 41, 38, 13, 37, 42, 2, 39, 39, 2, 42, 37, 13, 38, 41, 14, 35, 44, 9, 37, 42, 13, 33,
   46, 8, 35, 44, 12, 34, 45, 16, 30, 49, 11, 33, 46, 18, 28, 51, 12, 30, 49, 17, 25, 54, 7, 28,
   51, 12, 24, 55, 7, 25, 54, 9, 24, 55, 11, 23, 56, 13, 22, 57, 15, 20, 59, 13, 19, 60, 11, 17,
   62, 4, 18, 61, 6, 17, 62, 8, 15, 64, 5, 14, 65, 2, 14, 65, 4, 15, 64, 15, 11, 68, 11, 13, 66,
   12, 16, 63, 14, 16, 63, 15, 19, 60, 19, 19, 60, 19, 18, 61, 18, 17]
def n40b1A1 : List ℕ :=
  [4257, 285, 233, 4253, 342, 182, 4244, 403, 133, 4229, 467, 87, 4210, 528, 53, 4181, 591, 23,
   4146, 652, 11, 4096, 712, 15, 4032, 774, 4, 3981, 835, 2, 3922, 895, 5, 3859, 955, 8, 3796,
   1016, 6, 3737, 1077, 4, 3678, 1136, 11, 3612, 1196, 13, 3550, 1256, 15, 3488, 1317, 13, 3429,
   1378, 11, 3370, 1439, 9, 3311, 1500, 7, 3252, 1559, 12, 3188, 1621, 7, 3131, 1678, 17, 3064,
   1740, 12, 3007, 1798, 18, 2943, 1861, 11, 2887, 1919, 16, 2824, 1981, 12, 2766, 2043, 8, 2708,
   2101, 13, 2645, 2163, 9, 2587, 2221, 14, 2524, 2282, 13, 2464, 2348, 2, 2409, 2409, 2, 2348,
   2464, 13, 2282, 2524, 14, 2221, 2587, 9, 2163, 2645, 13, 2101, 2708, 8, 2043, 2766, 12, 1981,
   2824, 16, 1919, 2887, 11, 1861, 2943, 18, 1798, 3007, 12, 1740, 3064, 17, 1678, 3131, 7, 1621,
   3188, 12, 1559, 3252, 7, 1500, 3311, 9, 1439, 3370, 11, 1378, 3429, 13, 1317, 3488, 15, 1256,
   3550, 13, 1196, 3612, 11, 1136, 3678, 4, 1077, 3737, 6, 1016, 3796, 8, 955, 3859, 5, 895, 3922,
   2, 835, 3981, 4, 774, 4032, 15, 712, 4096, 11, 652, 4146, 23, 591, 4181, 53, 528, 4210, 87,
   467, 4229, 133, 403, 4244, 182, 342, 4253, 233, 285]
def n40b1Q1 : List ℕ :=
  [69, 17, 13, 70, 19, 10, 71, 22, 7, 71, 25, 6, 67, 33, 4, 67, 37, 2, 63, 51, 1, 61, 65, 1, 63,
   52, 1, 62, 60, 1, 61, 64, 1, 61, 64, 1, 62, 60, 1, 62, 60, 1, 60, 67, 1, 61, 63, 1, 61, 63, 1,
   62, 60, 1, 62, 60, 1, 62, 60, 1, 62, 60, 1, 60, 65, 1, 63, 58, 1, 58, 68, 1, 63, 58, 1, 59, 65,
   1, 64, 57, 1, 59, 64, 1, 63, 59, 1, 63, 59, 1, 59, 64, 1, 63, 59, 1, 59, 64, 1, 62, 61, 1, 67,
   56, 1, 62, 62, 1, 56, 67, 1, 61, 62, 1, 64, 59, 1, 59, 63, 1, 64, 59, 1, 59, 63, 1, 59, 63, 1,
   64, 59, 1, 57, 64, 1, 65, 59, 1, 58, 63, 1, 68, 58, 1, 58, 63, 1, 65, 60, 1, 60, 62, 1, 60, 62,
   1, 60, 62, 1, 60, 62, 1, 63, 61, 1, 63, 61, 1, 67, 60, 1, 60, 62, 1, 60, 62, 1, 64, 61, 1, 64,
   61, 1, 60, 62, 1, 52, 63, 1, 65, 61, 1, 51, 63, 2, 37, 67, 4, 33, 67, 6, 25, 71, 7, 22, 71, 10,
   19, 70, 13, 17]
theorem n40b1_1 : Row (2 * 40 - 1) 211 (1 * ((40 - 1) * (3 * 40 + 2))) n40b1G n40b1A1 n40b1Q1 := by
  decide +kernel
theorem n40b1_s1 : 2 * (∑ i ∈ range 211, per 211 n40b1A1 i) + 1 ≤ (2 * 40 ^ 2 - 1) * 211 * 1 := by
  decide +kernel

theorem case_n40b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 40 (t * ((40 - 1) * (3 * 40 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 40 211 1 1 (by norm_num) (by norm_num) (by norm_num) n40b1_1 n40b1_1
      (Nat.le_of_succ_le n40b1_s1) n40b1_s1 c

/-! ### r = 41, period 211 -/
def n41b1G : List ℕ :=
  [55, 26, 25, 56, 24, 23, 58, 23, 19, 61, 20, 22, 59, 22, 16, 63, 18, 15, 66, 15, 13, 67, 14, 6,
   68, 13, 10, 66, 15, 9, 64, 17, 3, 64, 17, 2, 63, 18, 1, 63, 18, 4, 62, 19, 7, 62, 19, 14, 59,
   22, 13, 57, 24, 8, 59, 22, 14, 56, 25, 13, 56, 25, 15, 55, 26, 17, 54, 27, 19, 54, 27, 24, 52,
   29, 26, 49, 32, 22, 49, 32, 21, 48, 33, 20, 47, 34, 19, 46, 35, 18, 48, 33, 26, 44, 37, 25, 43,
   38, 24, 41, 40, 19, 36, 45, 2, 40, 40, 2, 45, 36, 19, 40, 41, 24, 38, 43, 25, 37, 44, 26, 33,
   48, 18, 35, 46, 19, 34, 47, 20, 33, 48, 21, 32, 49, 22, 32, 49, 26, 29, 52, 24, 27, 54, 19, 27,
   54, 17, 26, 55, 15, 25, 56, 13, 25, 56, 14, 22, 59, 8, 24, 57, 13, 22, 59, 14, 19, 62, 7, 19,
   62, 4, 18, 63, 1, 18, 63, 2, 17, 64, 3, 17, 64, 9, 15, 66, 10, 13, 68, 6, 14, 67, 13, 15, 66,
   15, 18, 63, 16, 22, 59, 22, 20, 61, 19, 23, 58, 23, 24, 56, 25, 26]
def n41b1A1 : List ℕ :=
  [4407, 337, 269, 4405, 405, 207, 4397, 472, 152, 4384, 536, 107, 4362, 605, 61, 4338, 670, 30,
   4302, 734, 13, 4254, 797, 6, 4198, 858, 10, 4133, 920, 9, 4072, 983, 3, 4015, 1045, 2, 3954,
   1107, 1, 3893, 1168, 4, 3829, 1229, 7, 3765, 1289, 14, 3698, 1351, 13, 3637, 1414, 8, 3579,
   1474, 14, 3513, 1536, 13, 3452, 1597, 15, 3389, 1658, 17, 3326, 1719, 19, 3263, 1779, 24, 3198,
   1840, 26, 3135, 1903, 22, 3076, 1965, 21, 3015, 2027, 20, 2954, 2089, 19, 2893, 2151, 18, 2832,
   2209, 26, 2766, 2271, 25, 2705, 2333, 24, 2644, 2397, 19, 2585, 2468, 2, 2531, 2531, 2, 2468,
   2585, 19, 2397, 2644, 24, 2333, 2705, 25, 2271, 2766, 26, 2209, 2832, 18, 2151, 2893, 19, 2089,
   2954, 20, 2027, 3015, 21, 1965, 3076, 22, 1903, 3135, 26, 1840, 3198, 24, 1779, 3263, 19, 1719,
   3326, 17, 1658, 3389, 15, 1597, 3452, 13, 1536, 3513, 14, 1474, 3579, 8, 1414, 3637, 13, 1351,
   3698, 14, 1289, 3765, 7, 1229, 3829, 4, 1168, 3893, 1, 1107, 3954, 2, 1045, 4015, 3, 983, 4072,
   9, 920, 4133, 10, 858, 4198, 6, 797, 4254, 13, 734, 4302, 30, 670, 4338, 61, 605, 4362, 107,
   536, 4384, 152, 472, 4397, 207, 405, 4405, 269, 337]
def n41b1Q1 : List ℕ :=
  [81, 13, 11, 79, 17, 9, 76, 21, 8, 72, 27, 5, 74, 28, 4, 69, 38, 2, 66, 49, 1, 64, 57, 1, 62,
   66, 1, 63, 62, 1, 64, 58, 1, 63, 62, 1, 63, 62, 1, 62, 65, 1, 62, 65, 1, 61, 68, 1, 63, 62, 1,
   64, 59, 1, 61, 67, 1, 63, 62, 1, 62, 64, 1, 62, 64, 1, 62, 64, 1, 61, 66, 1, 62, 64, 1, 64, 60,
   1, 63, 62, 1, 63, 62, 1, 63, 62, 1, 63, 62, 1, 59, 67, 1, 63, 62, 1, 63, 62, 1, 65, 60, 1, 72,
   55, 1, 64, 64, 1, 55, 72, 1, 60, 65, 1, 62, 63, 1, 62, 63, 1, 67, 59, 1, 62, 63, 1, 62, 63, 1,
   62, 63, 1, 62, 63, 1, 60, 64, 1, 64, 62, 1, 66, 61, 1, 64, 62, 1, 64, 62, 1, 64, 62, 1, 62, 63,
   1, 67, 61, 1, 59, 64, 1, 62, 63, 1, 68, 61, 1, 65, 62, 1, 65, 62, 1, 62, 63, 1, 62, 63, 1, 58,
   64, 1, 62, 63, 1, 66, 62, 1, 57, 64, 1, 49, 66, 2, 38, 69, 4, 28, 74, 5, 27, 72, 8, 21, 76, 9,
   17, 79, 11, 13]
theorem n41b1_1 : Row (2 * 41 - 1) 211 (1 * ((41 - 1) * (3 * 41 + 2))) n41b1G n41b1A1 n41b1Q1 := by
  decide +kernel
theorem n41b1_s1 : 2 * (∑ i ∈ range 211, per 211 n41b1A1 i) + 1 ≤ (2 * 41 ^ 2 - 1) * 211 * 1 := by
  decide +kernel

theorem case_n41b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 41 (t * ((41 - 1) * (3 * 41 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 41 211 1 1 (by norm_num) (by norm_num) (by norm_num) n41b1_1 n41b1_1
      (Nat.le_of_succ_le n41b1_s1) n41b1_s1 c

/-! ### r = 42, period 217 -/
def n42b1G : List ℕ :=
  [60, 23, 26, 57, 26, 22, 61, 22, 23, 60, 23, 18, 63, 20, 17, 65, 18, 16, 67, 16, 11, 71, 12, 15,
   67, 16, 4, 68, 15, 2, 68, 15, 5, 67, 16, 8, 66, 17, 11, 64, 19, 9, 65, 18, 16, 63, 20, 18, 62,
   21, 20, 61, 22, 22, 59, 24, 20, 58, 25, 18, 57, 26, 16, 58, 25, 22, 56, 27, 25, 52, 31, 17, 55,
   28, 23, 53, 30, 25, 52, 31, 27, 51, 32, 29, 50, 33, 31, 46, 37, 24, 48, 35, 26, 47, 36, 28, 46,
   37, 30, 43, 40, 26, 41, 42, 18, 39, 44, 7, 41, 41, 7, 44, 39, 18, 42, 41, 26, 40, 43, 30, 37,
   46, 28, 36, 47, 26, 35, 48, 24, 37, 46, 31, 33, 50, 29, 32, 51, 27, 31, 52, 25, 30, 53, 23, 28,
   55, 17, 31, 52, 25, 27, 56, 22, 25, 58, 16, 26, 57, 18, 25, 58, 20, 24, 59, 22, 22, 61, 20, 21,
   62, 18, 20, 63, 16, 18, 65, 9, 19, 64, 11, 17, 66, 8, 16, 67, 5, 15, 68, 2, 15, 68, 4, 16, 67,
   15, 12, 71, 11, 16, 67, 16, 18, 65, 17, 20, 63, 18, 23, 60, 23, 22, 61, 22, 26, 57, 26, 23]
def n42b1A1 : List ℕ :=
  [4640, 343, 280, 4636, 414, 214, 4630, 480, 160, 4615, 550, 107, 4597, 617, 65, 4570, 684, 32,
   4534, 750, 11, 4488, 813, 15, 4421, 878, 4, 4367, 942, 2, 4305, 1005, 5, 4239, 1068, 8, 4173,
   1131, 11, 4107, 1195, 9, 4045, 1257, 16, 3976, 1320, 18, 3911, 1383, 20, 3846, 1446, 22, 3781,
   1510, 20, 3719, 1574, 18, 3657, 1638, 16, 3595, 1699, 22, 3528, 1761, 25, 3463, 1827, 17, 3405,
   1888, 23, 3338, 1950, 25, 3274, 2012, 27, 3210, 2074, 29, 3146, 2136, 31, 3082, 2202, 24, 3023,
   2264, 26, 2959, 2326, 28, 2895, 2388, 30, 2831, 2453, 26, 2770, 2520, 18, 2711, 2589, 7, 2653,
   2653, 7, 2589, 2711, 18, 2520, 2770, 26, 2453, 2831, 30, 2388, 2895, 28, 2326, 2959, 26, 2264,
   3023, 24, 2202, 3082, 31, 2136, 3146, 29, 2074, 3210, 27, 2012, 3274, 25, 1950, 3338, 23, 1888,
   3405, 17, 1827, 3463, 25, 1761, 3528, 22, 1699, 3595, 16, 1638, 3657, 18, 1574, 3719, 20, 1510,
   3781, 22, 1446, 3846, 20, 1383, 3911, 18, 1320, 3976, 16, 1257, 4045, 9, 1195, 4107, 11, 1131,
   4173, 8, 1068, 4239, 5, 1005, 4305, 2, 942, 4367, 4, 878, 4421, 15, 813, 4488, 11, 750, 4534,
   32, 684, 4570, 65, 617, 4597, 107, 550, 4615, 160, 480, 4630, 214, 414, 4636, 280, 343]
def n42b1Q1 : List ℕ :=
  [78, 15, 11, 82, 16, 10, 76, 22, 7, 77, 24, 6, 73, 31, 4, 71, 38, 2, 68, 47, 1, 64, 68, 1, 66,
   55, 1, 65, 63, 1, 64, 67, 1, 64, 67, 1, 64, 67, 1, 65, 63, 1, 63, 70, 1, 64, 66, 1, 64, 66, 1,
   64, 66, 1, 65, 63, 1, 65, 63, 1, 65, 63, 1, 62, 68, 1, 63, 66, 1, 67, 59, 1, 62, 68, 1, 63, 65,
   1, 63, 65, 1, 63, 65, 1, 63, 65, 1, 67, 60, 1, 63, 65, 1, 63, 65, 1, 63, 65, 1, 66, 62, 1, 68,
   60, 1, 70, 59, 1, 65, 65, 1, 59, 70, 1, 60, 68, 1, 62, 66, 1, 65, 63, 1, 65, 63, 1, 65, 63, 1,
   60, 67, 1, 65, 63, 1, 65, 63, 1, 65, 63, 1, 65, 63, 1, 68, 62, 1, 59, 67, 1, 66, 63, 1, 68, 62,
   1, 63, 65, 1, 63, 65, 1, 63, 65, 1, 66, 64, 1, 66, 64, 1, 66, 64, 1, 70, 63, 1, 63, 65, 1, 67,
   64, 1, 67, 64, 1, 67, 64, 1, 63, 65, 1, 55, 66, 1, 68, 64, 1, 47, 68, 2, 38, 71, 4, 31, 73, 6,
   24, 77, 7, 22, 76, 10, 16, 82, 11, 15]
theorem n42b1_1 : Row (2 * 42 - 1) 217 (1 * ((42 - 1) * (3 * 42 + 2))) n42b1G n42b1A1 n42b1Q1 := by
  decide +kernel
theorem n42b1_s1 : 2 * (∑ i ∈ range 217, per 217 n42b1A1 i) + 1 ≤ (2 * 42 ^ 2 - 1) * 217 * 1 := by
  decide +kernel

theorem case_n42b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 42 (t * ((42 - 1) * (3 * 42 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 42 217 1 1 (by norm_num) (by norm_num) (by norm_num) n42b1_1 n42b1_1
      (Nat.le_of_succ_le n42b1_s1) n42b1_s1 c

/-! ### r = 43, period 223 -/
def n43b1G : List ℕ :=
  [59, 26, 24, 61, 24, 23, 62, 23, 22, 63, 22, 20, 65, 20, 19, 66, 19, 13, 68, 17, 14, 71, 14, 7,
   71, 14, 6, 71, 14, 10, 70, 15, 14, 68, 17, 13, 66, 19, 7, 67, 18, 10, 66, 19, 13, 65, 20, 16,
   64, 21, 19, 61, 24, 14, 60, 25, 9, 62, 23, 15, 60, 25, 17, 59, 26, 19, 58, 27, 21, 57, 28, 23,
   57, 28, 28, 56, 29, 33, 52, 33, 29, 51, 34, 25, 51, 34, 24, 50, 35, 23, 49, 36, 22, 51, 34, 30,
   50, 35, 38, 47, 38, 39, 43, 42, 32, 42, 43, 25, 39, 46, 11, 42, 42, 11, 46, 39, 25, 43, 42, 32,
   42, 43, 39, 38, 47, 38, 35, 50, 30, 34, 51, 22, 36, 49, 23, 35, 50, 24, 34, 51, 25, 34, 51, 29,
   33, 52, 33, 29, 56, 28, 28, 57, 23, 28, 57, 21, 27, 58, 19, 26, 59, 17, 25, 60, 15, 23, 62, 9,
   25, 60, 14, 24, 61, 19, 21, 64, 16, 20, 65, 13, 19, 66, 10, 18, 67, 7, 19, 66, 13, 17, 68, 14,
   15, 70, 10, 14, 71, 6, 14, 71, 7, 14, 71, 14, 17, 68, 13, 19, 66, 19, 20, 65, 20, 22, 63, 22,
   23, 62, 23, 24, 61, 24, 26]
def n43b1A1 : List ℕ :=
  [4871, 357, 288, 4869, 425, 226, 4861, 494, 169, 4847, 563, 118, 4827, 632, 75, 4799, 701, 39,
   4765, 769, 14, 4720, 835, 7, 4661, 900, 6, 4597, 964, 10, 4529, 1028, 14, 4461, 1093, 13, 4397,
   1159, 7, 4337, 1223, 10, 4270, 1287, 13, 4203, 1351, 16, 4136, 1415, 19, 4069, 1481, 14, 4008,
   1547, 9, 3947, 1610, 15, 3878, 1674, 17, 3812, 1738, 19, 3746, 1802, 21, 3680, 1866, 23, 3614,
   1929, 28, 3546, 1992, 33, 3478, 2058, 29, 3416, 2124, 25, 3354, 2189, 24, 3290, 2254, 23, 3226,
   2319, 22, 3162, 2380, 30, 3093, 2441, 38, 3024, 2505, 39, 2959, 2573, 32, 2898, 2641, 25, 2837,
   2713, 11, 2779, 2779, 11, 2713, 2837, 25, 2641, 2898, 32, 2573, 2959, 39, 2505, 3024, 38, 2441,
   3093, 30, 2380, 3162, 22, 2319, 3226, 23, 2254, 3290, 24, 2189, 3354, 25, 2124, 3416, 29, 2058,
   3478, 33, 1992, 3546, 28, 1929, 3614, 23, 1866, 3680, 21, 1802, 3746, 19, 1738, 3812, 17, 1674,
   3878, 15, 1610, 3947, 9, 1547, 4008, 14, 1481, 4069, 19, 1415, 4136, 16, 1351, 4203, 13, 1287,
   4270, 10, 1223, 4337, 7, 1159, 4397, 13, 1093, 4461, 14, 1028, 4529, 10, 964, 4597, 6, 900,
   4661, 7, 835, 4720, 14, 769, 4765, 39, 701, 4799, 75, 632, 4827, 118, 563, 4847, 169, 494,
   4861, 226, 425, 4869, 288, 357]
def n43b1Q1 : List ℕ :=
  [83, 14, 12, 80, 18, 10, 79, 22, 8, 77, 26, 6, 75, 32, 4, 73, 37, 3, 71, 46, 1, 67, 60, 1, 66,
   65, 1, 65, 69, 1, 65, 69, 1, 66, 65, 1, 67, 61, 1, 65, 68, 1, 65, 68, 1, 65, 68, 1, 65, 68, 1,
   67, 62, 1, 67, 62, 1, 64, 70, 1, 65, 67, 1, 65, 67, 1, 65, 67, 1, 65, 67, 1, 64, 69, 1, 64, 69,
   1, 67, 63, 1, 67, 63, 1, 66, 65, 1, 66, 65, 1, 66, 65, 1, 62, 70, 1, 62, 70, 1, 65, 66, 1, 69,
   62, 1, 69, 62, 1, 73, 59, 1, 67, 67, 1, 59, 73, 1, 62, 69, 1, 62, 69, 1, 66, 65, 1, 70, 62, 1,
   70, 62, 1, 65, 66, 1, 65, 66, 1, 65, 66, 1, 63, 67, 1, 63, 67, 1, 69, 64, 1, 69, 64, 1, 67, 65,
   1, 67, 65, 1, 67, 65, 1, 67, 65, 1, 70, 64, 1, 62, 67, 1, 62, 67, 1, 68, 65, 1, 68, 65, 1, 68,
   65, 1, 68, 65, 1, 61, 67, 1, 65, 66, 1, 69, 65, 1, 69, 65, 1, 65, 66, 1, 60, 67, 1, 46, 71, 3,
   37, 73, 4, 32, 75, 6, 26, 77, 8, 22, 79, 10, 18, 80, 12, 14]
theorem n43b1_1 : Row (2 * 43 - 1) 223 (1 * ((43 - 1) * (3 * 43 + 2))) n43b1G n43b1A1 n43b1Q1 := by
  decide +kernel
theorem n43b1_s1 : 2 * (∑ i ∈ range 223, per 223 n43b1A1 i) + 1 ≤ (2 * 43 ^ 2 - 1) * 223 * 1 := by
  decide +kernel

theorem case_n43b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 43 (t * ((43 - 1) * (3 * 43 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 43 223 1 1 (by norm_num) (by norm_num) (by norm_num) n43b1_1 n43b1_1
      (Nat.le_of_succ_le n43b1_s1) n43b1_s1 c

/-! ### r = 44, period 229 -/
def n44b1G : List ℕ :=
  [63, 24, 25, 61, 26, 23, 64, 23, 24, 63, 24, 19, 68, 19, 18, 67, 20, 15, 72, 15, 14, 73, 14, 7,
   73, 14, 5, 72, 15, 3, 71, 16, 1, 71, 16, 4, 70, 17, 7, 68, 19, 5, 67, 20, 3, 68, 19, 10, 65,
   22, 8, 65, 22, 10, 65, 22, 16, 64, 23, 22, 61, 26, 20, 60, 27, 18, 61, 26, 24, 60, 27, 30, 56,
   31, 25, 57, 30, 28, 56, 31, 30, 55, 32, 32, 51, 36, 25, 53, 34, 27, 52, 35, 29, 51, 36, 31, 50,
   37, 33, 49, 38, 35, 48, 39, 37, 43, 44, 27, 43, 44, 19, 41, 46, 8, 43, 43, 8, 46, 41, 19, 44,
   43, 27, 44, 43, 37, 39, 48, 35, 38, 49, 33, 37, 50, 31, 36, 51, 29, 35, 52, 27, 34, 53, 25, 36,
   51, 32, 32, 55, 30, 31, 56, 28, 30, 57, 25, 31, 56, 30, 27, 60, 24, 26, 61, 18, 27, 60, 20, 26,
   61, 22, 23, 64, 16, 22, 65, 10, 22, 65, 8, 22, 65, 10, 19, 68, 3, 20, 67, 5, 19, 68, 7, 17, 70,
   4, 16, 71, 1, 16, 71, 3, 15, 72, 5, 14, 73, 7, 14, 73, 14, 15, 72, 15, 20, 67, 18, 19, 68, 19,
   24, 63, 24, 23, 64, 23, 26, 61, 25, 24]
def n44b1A1 : List ℕ :=
  [5124, 360, 293, 5121, 432, 226, 5114, 502, 168, 5099, 576, 111, 5081, 645, 70, 5051, 717, 30,
   5017, 785, 14, 4964, 852, 7, 4904, 919, 5, 4839, 986, 3, 4774, 1053, 1, 4709, 1119, 4, 4640,
   1185, 7, 4571, 1252, 5, 4506, 1319, 3, 4441, 1384, 10, 4369, 1451, 8, 4304, 1517, 10, 4236,
   1582, 16, 4165, 1647, 22, 4094, 1714, 20, 4029, 1781, 18, 3964, 1845, 24, 3894, 1909, 30, 3824,
   1977, 25, 3761, 2042, 28, 3693, 2107, 30, 3626, 2172, 32, 3559, 2241, 25, 3497, 2306, 27, 3430,
   2371, 29, 3363, 2436, 31, 3296, 2501, 33, 3229, 2566, 35, 3162, 2631, 37, 3095, 2702, 27, 3034,
   2772, 19, 2972, 2844, 8, 2911, 2911, 8, 2844, 2972, 19, 2772, 3034, 27, 2702, 3095, 37, 2631,
   3162, 35, 2566, 3229, 33, 2501, 3296, 31, 2436, 3363, 29, 2371, 3430, 27, 2306, 3497, 25, 2241,
   3559, 32, 2172, 3626, 30, 2107, 3693, 28, 2042, 3761, 25, 1977, 3824, 30, 1909, 3894, 24, 1845,
   3964, 18, 1781, 4029, 20, 1714, 4094, 22, 1647, 4165, 16, 1582, 4236, 10, 1517, 4304, 8, 1451,
   4369, 10, 1384, 4441, 3, 1319, 4506, 5, 1252, 4571, 7, 1185, 4640, 4, 1119, 4709, 1, 1053,
   4774, 3, 986, 4839, 5, 919, 4904, 7, 852, 4964, 14, 785, 5017, 30, 717, 5051, 70, 645, 5081,
   111, 576, 5099, 168, 502, 5114, 226, 432, 5121, 293, 360]
def n44b1Q1 : List ℕ :=
  [82, 15, 12, 84, 17, 10, 80, 22, 7, 81, 24, 6, 75, 34, 4, 76, 36, 2, 70, 53, 1, 68, 61, 1, 68,
   66, 1, 68, 66, 1, 68, 66, 1, 67, 70, 1, 67, 70, 1, 68, 66, 1, 68, 66, 1, 66, 73, 1, 68, 66, 1,
   67, 69, 1, 66, 72, 1, 66, 72, 1, 68, 66, 1, 68, 66, 1, 65, 71, 1, 65, 71, 1, 69, 64, 1, 66, 69,
   1, 66, 68, 1, 66, 68, 1, 70, 63, 1, 66, 68, 1, 66, 68, 1, 66, 68, 1, 66, 68, 1, 66, 68, 1, 66,
   68, 1, 72, 62, 1, 71, 63, 1, 73, 62, 1, 68, 68, 1, 62, 73, 1, 63, 71, 1, 62, 72, 1, 68, 66, 1,
   68, 66, 1, 68, 66, 1, 68, 66, 1, 68, 66, 1, 68, 66, 1, 63, 70, 1, 68, 66, 1, 68, 66, 1, 69, 66,
   1, 64, 69, 1, 71, 65, 1, 71, 65, 1, 66, 68, 1, 66, 68, 1, 72, 66, 1, 72, 66, 1, 69, 67, 1, 66,
   68, 1, 73, 66, 1, 66, 68, 1, 66, 68, 1, 70, 67, 1, 70, 67, 1, 66, 68, 1, 66, 68, 1, 66, 68, 1,
   61, 68, 1, 53, 70, 2, 36, 76, 4, 34, 75, 6, 24, 81, 7, 22, 80, 10, 17, 84, 12, 15]
theorem n44b1_1 : Row (2 * 44 - 1) 229 (1 * ((44 - 1) * (3 * 44 + 2))) n44b1G n44b1A1 n44b1Q1 := by
  decide +kernel
theorem n44b1_s1 : 2 * (∑ i ∈ range 229, per 229 n44b1A1 i) + 1 ≤ (2 * 44 ^ 2 - 1) * 229 * 1 := by
  decide +kernel

theorem case_n44b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 44 (t * ((44 - 1) * (3 * 44 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 44 229 1 1 (by norm_num) (by norm_num) (by norm_num) n44b1_1 n44b1_1
      (Nat.le_of_succ_le n44b1_s1) n44b1_s1 c

/-! ### r = 45, period 241 -/
def n45b1G : List ℕ :=
  [68, 21, 18, 71, 18, 18, 71, 18, 19, 70, 19, 17, 72, 17, 15, 72, 17, 14, 73, 16, 14, 75, 14, 2,
   77, 12, 7, 75, 14, 6, 74, 15, 5, 74, 15, 9, 73, 16, 13, 70, 19, 7, 70, 19, 6, 70, 19, 9, 69,
   20, 12, 68, 21, 15, 68, 21, 22, 65, 24, 21, 63, 26, 16, 65, 24, 22, 60, 29, 14, 62, 27, 16, 61,
   28, 18, 60, 29, 20, 59, 30, 22, 57, 32, 21, 55, 34, 17, 55, 34, 16, 54, 35, 15, 53, 36, 14, 52,
   37, 13, 51, 38, 12, 50, 39, 11, 53, 36, 22, 51, 38, 30, 45, 44, 23, 46, 43, 22, 41, 48, 8, 44,
   44, 8, 48, 41, 22, 43, 46, 23, 44, 45, 30, 38, 51, 22, 36, 53, 11, 39, 50, 12, 38, 51, 13, 37,
   52, 14, 36, 53, 15, 35, 54, 16, 34, 55, 17, 34, 55, 21, 32, 57, 22, 30, 59, 20, 29, 60, 18, 28,
   61, 16, 27, 62, 14, 29, 60, 22, 24, 65, 16, 26, 63, 21, 24, 65, 22, 21, 68, 15, 21, 68, 12, 20,
   69, 9, 19, 70, 6, 19, 70, 7, 19, 70, 13, 16, 73, 9, 15, 74, 5, 15, 74, 6, 14, 75, 7, 12, 77, 2,
   14, 75, 14, 16, 73, 14, 17, 72, 15, 17, 72, 17, 19, 70, 19, 18, 71, 18, 18, 71, 18, 21]
def n45b1A1 : List ℕ :=
  [5440, 334, 270, 5439, 396, 215, 5429, 461, 164, 5412, 530, 114, 5391, 598, 75, 5360, 668, 40,
   5323, 738, 14, 5277, 808, 2, 5219, 875, 7, 5147, 943, 6, 5080, 1011, 5, 5013, 1078, 9, 4942,
   1145, 13, 4871, 1214, 7, 4808, 1282, 6, 4741, 1349, 9, 4671, 1416, 12, 4601, 1483, 15, 4531,
   1549, 22, 4458, 1617, 21, 4391, 1686, 16, 4327, 1752, 22, 4255, 1822, 14, 4193, 1889, 16, 4124,
   1956, 18, 4055, 2023, 20, 3986, 2090, 22, 3917, 2158, 21, 3850, 2227, 17, 3785, 2295, 16, 3718,
   2363, 15, 3651, 2431, 14, 3584, 2499, 13, 3517, 2567, 12, 3450, 2635, 11, 3383, 2698, 22, 3309,
   2762, 30, 3237, 2833, 23, 3173, 2901, 22, 3106, 2976, 8, 3045, 3045, 8, 2976, 3106, 22, 2901,
   3173, 23, 2833, 3237, 30, 2762, 3309, 22, 2698, 3383, 11, 2635, 3450, 12, 2567, 3517, 13, 2499,
   3584, 14, 2431, 3651, 15, 2363, 3718, 16, 2295, 3785, 17, 2227, 3850, 21, 2158, 3917, 22, 2090,
   3986, 20, 2023, 4055, 18, 1956, 4124, 16, 1889, 4193, 14, 1822, 4255, 22, 1752, 4327, 16, 1686,
   4391, 21, 1617, 4458, 22, 1549, 4531, 15, 1483, 4601, 12, 1416, 4671, 9, 1349, 4741, 6, 1282,
   4808, 7, 1214, 4871, 13, 1145, 4942, 9, 1078, 5013, 5, 1011, 5080, 6, 943, 5147, 7, 875, 5219,
   2, 808, 5277, 14, 738, 5323, 40, 668, 5360, 75, 598, 5391, 114, 530, 5412, 164, 461, 5429, 215,
   396, 5439, 270, 334]
def n45b1Q1 : List ℕ :=
  [80, 16, 15, 77, 22, 12, 77, 26, 9, 78, 28, 7, 75, 36, 5, 75, 40, 3, 73, 47, 1, 71, 58, 1, 68,
   73, 1, 69, 68, 1, 69, 68, 1, 68, 72, 1, 68, 72, 1, 70, 64, 1, 69, 68, 1, 68, 71, 1, 68, 71, 1,
   68, 71, 1, 67, 74, 1, 69, 68, 1, 70, 65, 1, 67, 73, 1, 71, 63, 1, 68, 70, 1, 68, 70, 1, 68, 70,
   1, 68, 70, 1, 69, 68, 1, 70, 66, 1, 69, 68, 1, 69, 68, 1, 69, 68, 1, 69, 68, 1, 69, 68, 1, 69,
   68, 1, 64, 75, 1, 65, 73, 1, 72, 65, 1, 69, 68, 1, 76, 62, 1, 70, 70, 1, 62, 76, 1, 68, 69, 1,
   65, 72, 1, 73, 65, 1, 75, 64, 1, 68, 69, 1, 68, 69, 1, 68, 69, 1, 68, 69, 1, 68, 69, 1, 68, 69,
   1, 66, 70, 1, 68, 69, 1, 70, 68, 1, 70, 68, 1, 70, 68, 1, 70, 68, 1, 63, 71, 1, 73, 67, 1, 65,
   70, 1, 68, 69, 1, 74, 67, 1, 71, 68, 1, 71, 68, 1, 71, 68, 1, 68, 69, 1, 64, 70, 1, 72, 68, 1,
   72, 68, 1, 68, 69, 1, 68, 69, 1, 73, 68, 1, 58, 71, 1, 47, 73, 3, 40, 75, 5, 36, 75, 7, 28, 78,
   9, 26, 77, 12, 22, 77, 15, 16]
theorem n45b1_1 : Row (2 * 45 - 1) 241 (1 * ((45 - 1) * (3 * 45 + 2))) n45b1G n45b1A1 n45b1Q1 := by
  decide +kernel
theorem n45b1_s1 : 2 * (∑ i ∈ range 241, per 241 n45b1A1 i) + 1 ≤ (2 * 45 ^ 2 - 1) * 241 * 1 := by
  decide +kernel

theorem case_n45b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 45 (t * ((45 - 1) * (3 * 45 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 45 241 1 1 (by norm_num) (by norm_num) (by norm_num) n45b1_1 n45b1_1
      (Nat.le_of_succ_le n45b1_s1) n45b1_s1 c

/-! ### r = 46, period 247 -/
def n46b1G : List ℕ :=
  [73, 18, 17, 74, 17, 17, 74, 17, 17, 74, 17, 18, 73, 18, 17, 74, 17, 16, 74, 17, 15, 76, 15, 13,
   76, 15, 1, 78, 13, 5, 76, 15, 3, 75, 16, 1, 75, 16, 4, 74, 17, 7, 72, 19, 5, 71, 20, 3, 70, 21,
   1, 71, 20, 8, 69, 22, 10, 68, 23, 12, 68, 23, 18, 65, 26, 16, 64, 27, 14, 63, 28, 12, 62, 29,
   10, 63, 28, 15, 60, 31, 13, 58, 33, 8, 61, 30, 17, 59, 32, 23, 54, 37, 16, 57, 34, 21, 56, 35,
   26, 53, 38, 24, 54, 37, 29, 50, 41, 25, 51, 40, 27, 50, 41, 29, 48, 43, 27, 43, 48, 14, 43, 48,
   3, 45, 45, 3, 48, 43, 14, 48, 43, 27, 43, 48, 29, 41, 50, 27, 40, 51, 25, 41, 50, 29, 37, 54,
   24, 38, 53, 26, 35, 56, 21, 34, 57, 16, 37, 54, 23, 32, 59, 17, 30, 61, 8, 33, 58, 13, 31, 60,
   15, 28, 63, 10, 29, 62, 12, 28, 63, 14, 27, 64, 16, 26, 65, 18, 23, 68, 12, 23, 68, 10, 22, 69,
   8, 20, 71, 1, 21, 70, 3, 20, 71, 5, 19, 72, 7, 17, 74, 4, 16, 75, 1, 16, 75, 3, 15, 76, 5, 13,
   78, 1, 15, 76, 13, 15, 76, 15, 17, 74, 16, 17, 74, 17, 18, 73, 18, 17, 74, 17, 17, 74, 17, 17,
   74, 17, 18]
def n46b1A1 : List ℕ :=
  [5684, 347, 289, 5681, 407, 236, 5671, 470, 187, 5654, 536, 142, 5630, 606, 98, 5602, 676, 62,
   5566, 748, 30, 5524, 819, 13, 5469, 890, 1, 5410, 959, 5, 5337, 1029, 3, 5269, 1099, 1, 5201,
   1168, 4, 5129, 1237, 7, 5057, 1307, 5, 4989, 1377, 3, 4921, 1447, 1, 4853, 1515, 8, 4778, 1584,
   10, 4707, 1653, 12, 4636, 1721, 18, 4562, 1791, 16, 4494, 1861, 14, 4426, 1931, 12, 4358, 2001,
   10, 4290, 2069, 15, 4217, 2139, 13, 4149, 2210, 8, 4083, 2276, 17, 4008, 2343, 23, 3935, 2415,
   16, 3870, 2482, 21, 3798, 2549, 26, 3726, 2619, 24, 3658, 2686, 29, 3586, 2757, 25, 3519, 2825,
   27, 3449, 2893, 29, 3379, 2963, 27, 3311, 3039, 14, 3248, 3114, 3, 3184, 3184, 3, 3114, 3248,
   14, 3039, 3311, 27, 2963, 3379, 29, 2893, 3449, 27, 2825, 3519, 25, 2757, 3586, 29, 2686, 3658,
   24, 2619, 3726, 26, 2549, 3798, 21, 2482, 3870, 16, 2415, 3935, 23, 2343, 4008, 17, 2276, 4083,
   8, 2210, 4149, 13, 2139, 4217, 15, 2069, 4290, 10, 2001, 4358, 12, 1931, 4426, 14, 1861, 4494,
   16, 1791, 4562, 18, 1721, 4636, 12, 1653, 4707, 10, 1584, 4778, 8, 1515, 4853, 1, 1447, 4921,
   3, 1377, 4989, 5, 1307, 5057, 7, 1237, 5129, 4, 1168, 5201, 1, 1099, 5269, 3, 1029, 5337, 5,
   959, 5410, 1, 890, 5469, 13, 819, 5524, 30, 748, 5566, 62, 676, 5602, 98, 606, 5630, 142, 536,
   5654, 187, 470, 5671, 236, 407, 5681, 289, 347]
def n46b1Q1 : List ℕ :=
  [78, 20, 17, 77, 24, 14, 77, 28, 11, 77, 32, 8, 78, 34, 6, 76, 40, 4, 76, 44, 2, 73, 55, 1, 72,
   60, 1, 70, 74, 1, 71, 69, 1, 71, 69, 1, 70, 73, 1, 70, 73, 1, 71, 69, 1, 71, 69, 1, 71, 69, 1,
   69, 76, 1, 70, 72, 1, 70, 72, 1, 69, 75, 1, 71, 69, 1, 71, 69, 1, 71, 69, 1, 71, 69, 1, 69, 74,
   1, 71, 69, 1, 72, 67, 1, 67, 76, 1, 68, 74, 1, 73, 66, 1, 68, 73, 1, 68, 73, 1, 71, 69, 1, 68,
   73, 1, 72, 68, 1, 69, 71, 1, 69, 71, 1, 71, 69, 1, 77, 64, 1, 76, 65, 1, 71, 71, 1, 65, 76, 1,
   64, 77, 1, 69, 71, 1, 71, 69, 1, 71, 69, 1, 68, 72, 1, 73, 68, 1, 69, 71, 1, 73, 68, 1, 73, 68,
   1, 66, 73, 1, 74, 68, 1, 76, 67, 1, 67, 72, 1, 69, 71, 1, 74, 69, 1, 69, 71, 1, 69, 71, 1, 69,
   71, 1, 69, 71, 1, 75, 69, 1, 72, 70, 1, 72, 70, 1, 76, 69, 1, 69, 71, 1, 69, 71, 1, 69, 71, 1,
   73, 70, 1, 73, 70, 1, 69, 71, 1, 69, 71, 1, 74, 70, 1, 60, 72, 1, 55, 73, 2, 44, 76, 4, 40, 76,
   6, 34, 78, 8, 32, 77, 11, 28, 77, 14, 24, 77, 17, 20]
theorem n46b1_1 : Row (2 * 46 - 1) 247 (1 * ((46 - 1) * (3 * 46 + 2))) n46b1G n46b1A1 n46b1Q1 := by
  decide +kernel
theorem n46b1_s1 : 2 * (∑ i ∈ range 247, per 247 n46b1A1 i) + 1 ≤ (2 * 46 ^ 2 - 1) * 247 * 1 := by
  decide +kernel

theorem case_n46b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 46 (t * ((46 - 1) * (3 * 46 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 46 247 1 1 (by norm_num) (by norm_num) (by norm_num) n46b1_1 n46b1_1
      (Nat.le_of_succ_le n46b1_s1) n46b1_s1 c

/-! ### r = 47, period 247 -/
def n47b1G : List ℕ :=
  [67, 26, 25, 67, 26, 25, 68, 25, 23, 69, 24, 18, 74, 19, 21, 72, 21, 13, 76, 17, 11, 80, 13, 10,
   79, 14, 9, 77, 16, 2, 78, 15, 6, 77, 16, 10, 77, 16, 19, 73, 20, 13, 74, 19, 16, 73, 20, 19,
   72, 21, 22, 70, 23, 21, 70, 23, 24, 67, 26, 19, 66, 27, 14, 68, 25, 20, 64, 29, 15, 65, 28, 17,
   64, 29, 19, 63, 30, 21, 62, 31, 23, 62, 31, 28, 61, 32, 33, 59, 34, 35, 57, 36, 34, 55, 38, 30,
   55, 38, 29, 54, 39, 28, 56, 37, 36, 52, 41, 35, 51, 42, 34, 50, 43, 33, 47, 46, 26, 47, 46, 21,
   43, 50, 7, 46, 46, 7, 50, 43, 21, 46, 47, 26, 46, 47, 33, 43, 50, 34, 42, 51, 35, 41, 52, 36,
   37, 56, 28, 39, 54, 29, 38, 55, 30, 38, 55, 34, 36, 57, 35, 34, 59, 33, 32, 61, 28, 31, 62, 23,
   31, 62, 21, 30, 63, 19, 29, 64, 17, 28, 65, 15, 29, 64, 20, 25, 68, 14, 27, 66, 19, 26, 67, 24,
   23, 70, 21, 23, 70, 22, 21, 72, 19, 20, 73, 16, 19, 74, 13, 20, 73, 19, 16, 77, 10, 16, 77, 6,
   15, 78, 2, 16, 77, 9, 14, 79, 10, 13, 80, 11, 17, 76, 13, 21, 72, 21, 19, 74, 18, 24, 69, 23,
   25, 68, 25, 26, 67, 25, 26]
def n47b1A1 : List ℕ :=
  [5886, 390, 317, 5884, 465, 247, 5876, 542, 182, 5862, 619, 123, 5843, 691, 81, 5810, 768, 37,
   5776, 841, 11, 5727, 912, 10, 5657, 983, 9, 5587, 1055, 2, 5522, 1125, 6, 5448, 1195, 10, 5374,
   1264, 19, 5296, 1336, 13, 5230, 1406, 16, 5157, 1476, 19, 5084, 1546, 22, 5011, 1617, 21, 4941,
   1687, 24, 4868, 1759, 19, 4801, 1831, 14, 4734, 1900, 20, 4659, 1972, 15, 4592, 2042, 17, 4520,
   2112, 19, 4448, 2182, 21, 4376, 2252, 23, 4304, 2321, 28, 4230, 2390, 33, 4156, 2460, 35, 4084,
   2531, 34, 4014, 2603, 30, 3946, 2674, 29, 3876, 2745, 28, 3806, 2812, 36, 3731, 2883, 35, 3661,
   2954, 34, 3591, 3025, 33, 3521, 3099, 26, 3454, 3172, 21, 3386, 3250, 7, 3322, 3322, 7, 3250,
   3386, 21, 3172, 3454, 26, 3099, 3521, 33, 3025, 3591, 34, 2954, 3661, 35, 2883, 3731, 36, 2812,
   3806, 28, 2745, 3876, 29, 2674, 3946, 30, 2603, 4014, 34, 2531, 4084, 35, 2460, 4156, 33, 2390,
   4230, 28, 2321, 4304, 23, 2252, 4376, 21, 2182, 4448, 19, 2112, 4520, 17, 2042, 4592, 15, 1972,
   4659, 20, 1900, 4734, 14, 1831, 4801, 19, 1759, 4868, 24, 1687, 4941, 21, 1617, 5011, 22, 1546,
   5084, 19, 1476, 5157, 16, 1406, 5230, 13, 1336, 5296, 19, 1264, 5374, 10, 1195, 5448, 6, 1125,
   5522, 2, 1055, 5587, 9, 983, 5657, 10, 912, 5727, 11, 841, 5776, 37, 768, 5810, 81, 691, 5843,
   123, 619, 5862, 182, 542, 5876, 247, 465, 5884, 317, 390]
def n47b1Q1 : List ℕ :=
  [88, 15, 13, 88, 18, 10, 87, 22, 8, 85, 26, 7, 79, 37, 4, 81, 37, 3, 76, 50, 1, 72, 71, 1, 72,
   71, 1, 73, 66, 1, 71, 75, 1, 71, 75, 1, 70, 79, 1, 73, 67, 1, 71, 74, 1, 71, 74, 1, 71, 74, 1,
   72, 71, 1, 71, 74, 1, 73, 68, 1, 73, 68, 1, 70, 76, 1, 73, 68, 1, 71, 73, 1, 71, 73, 1, 71, 73,
   1, 71, 73, 1, 70, 75, 1, 70, 75, 1, 71, 73, 1, 72, 71, 1, 73, 69, 1, 72, 71, 1, 72, 71, 1, 68,
   76, 1, 72, 71, 1, 72, 71, 1, 72, 71, 1, 75, 68, 1, 74, 69, 1, 79, 65, 1, 73, 73, 1, 65, 79, 1,
   69, 74, 1, 68, 75, 1, 71, 72, 1, 71, 72, 1, 71, 72, 1, 76, 68, 1, 71, 72, 1, 71, 72, 1, 69, 73,
   1, 71, 72, 1, 73, 71, 1, 75, 70, 1, 75, 70, 1, 73, 71, 1, 73, 71, 1, 73, 71, 1, 73, 71, 1, 68,
   73, 1, 76, 70, 1, 68, 73, 1, 68, 73, 1, 74, 71, 1, 71, 72, 1, 74, 71, 1, 74, 71, 1, 74, 71, 1,
   67, 73, 1, 79, 70, 1, 75, 71, 1, 75, 71, 1, 66, 73, 1, 71, 72, 1, 71, 72, 1, 50, 76, 3, 37, 81,
   4, 37, 79, 7, 26, 85, 8, 22, 87, 10, 18, 88, 13, 15]
theorem n47b1_1 : Row (2 * 47 - 1) 247 (1 * ((47 - 1) * (3 * 47 + 2))) n47b1G n47b1A1 n47b1Q1 := by
  decide +kernel
theorem n47b1_s1 : 2 * (∑ i ∈ range 247, per 247 n47b1A1 i) + 1 ≤ (2 * 47 ^ 2 - 1) * 247 * 1 := by
  decide +kernel

theorem case_n47b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 47 (t * ((47 - 1) * (3 * 47 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 47 247 1 1 (by norm_num) (by norm_num) (by norm_num) n47b1_1 n47b1_1
      (Nat.le_of_succ_le n47b1_s1) n47b1_s1 c

/-! ### r = 48, period 253 -/
def n48b1G : List ℕ :=
  [67, 27, 25, 70, 25, 25, 70, 25, 21, 74, 21, 22, 73, 22, 20, 75, 20, 18, 77, 18, 5, 82, 13, 3,
   82, 13, 7, 80, 15, 5, 80, 15, 9, 78, 17, 7, 78, 17, 10, 76, 19, 8, 75, 20, 6, 74, 21, 4, 73,
   22, 2, 74, 21, 9, 71, 24, 7, 71, 24, 9, 71, 24, 15, 69, 26, 17, 67, 28, 15, 67, 28, 17, 64, 31,
   12, 67, 28, 22, 61, 34, 14, 60, 35, 6, 64, 31, 15, 62, 33, 21, 59, 36, 19, 59, 36, 20, 59, 36,
   25, 57, 38, 27, 55, 40, 25, 55, 40, 27, 54, 41, 29, 53, 42, 31, 52, 43, 33, 49, 46, 29, 47, 48,
   21, 45, 50, 10, 47, 47, 10, 50, 45, 21, 48, 47, 29, 46, 49, 33, 43, 52, 31, 42, 53, 29, 41, 54,
   27, 40, 55, 25, 40, 55, 27, 38, 57, 25, 36, 59, 20, 36, 59, 19, 36, 59, 21, 33, 62, 15, 31, 64,
   6, 35, 60, 14, 34, 61, 22, 28, 67, 12, 31, 64, 17, 28, 67, 15, 28, 67, 17, 26, 69, 15, 24, 71,
   9, 24, 71, 7, 24, 71, 9, 21, 74, 2, 22, 73, 4, 21, 74, 6, 20, 75, 8, 19, 76, 10, 17, 78, 7, 17,
   78, 9, 15, 80, 5, 15, 80, 7, 13, 82, 3, 13, 82, 5, 18, 77, 18, 20, 75, 20, 22, 73, 22, 21, 74,
   21, 25, 70, 25, 25, 70, 25, 27]
def n48b1A1 : List ℕ :=
  [6162, 396, 319, 6160, 471, 250, 6151, 549, 184, 6138, 623, 131, 6114, 701, 79, 6086, 779, 36,
   6049, 856, 5, 6002, 929, 3, 5931, 1001, 7, 5855, 1074, 5, 5784, 1146, 9, 5708, 1219, 7, 5637,
   1291, 10, 5562, 1364, 8, 5491, 1437, 6, 5420, 1510, 4, 5349, 1583, 2, 5278, 1654, 9, 5200,
   1727, 7, 5129, 1799, 9, 5055, 1870, 15, 4978, 1942, 17, 4904, 2015, 15, 4833, 2087, 17, 4759,
   2161, 12, 4690, 2230, 22, 4611, 2305, 14, 4544, 2380, 6, 4477, 2449, 15, 4399, 2519, 21, 4323,
   2592, 19, 4252, 2664, 20, 4179, 2734, 25, 4104, 2805, 27, 4031, 2878, 25, 3960, 2949, 27, 3887,
   3020, 29, 3814, 3091, 31, 3741, 3162, 33, 3668, 3236, 29, 3598, 3312, 21, 3530, 3390, 10, 3463,
   3463, 10, 3390, 3530, 21, 3312, 3598, 29, 3236, 3668, 33, 3162, 3741, 31, 3091, 3814, 29, 3020,
   3887, 27, 2949, 3960, 25, 2878, 4031, 27, 2805, 4104, 25, 2734, 4179, 20, 2664, 4252, 19, 2592,
   4323, 21, 2519, 4399, 15, 2449, 4477, 6, 2380, 4544, 14, 2305, 4611, 22, 2230, 4690, 12, 2161,
   4759, 17, 2087, 4833, 15, 2015, 4904, 17, 1942, 4978, 15, 1870, 5055, 9, 1799, 5129, 7, 1727,
   5200, 9, 1654, 5278, 2, 1583, 5349, 4, 1510, 5420, 6, 1437, 5491, 8, 1364, 5562, 10, 1291,
   5637, 7, 1219, 5708, 9, 1146, 5784, 5, 1074, 5855, 7, 1001, 5931, 3, 929, 6002, 5, 856, 6049,
   36, 779, 6086, 79, 701, 6114, 131, 623, 6138, 184, 549, 6151, 250, 471, 6160, 319, 396]
def n48b1Q1 : List ℕ :=
  [92, 15, 13, 88, 19, 10, 88, 22, 9, 83, 30, 6, 84, 32, 4, 82, 39, 2, 79, 48, 1, 74, 72, 1, 73,
   77, 1, 74, 72, 1, 73, 77, 1, 74, 72, 1, 73, 76, 1, 74, 72, 1, 74, 72, 1, 74, 72, 1, 74, 72, 1,
   72, 79, 1, 74, 72, 1, 73, 75, 1, 72, 78, 1, 73, 75, 1, 74, 72, 1, 73, 75, 1, 75, 70, 1, 70, 80,
   1, 76, 68, 1, 76, 68, 1, 70, 79, 1, 71, 77, 1, 74, 72, 1, 73, 74, 1, 71, 76, 1, 72, 74, 1, 74,
   72, 1, 72, 74, 1, 72, 74, 1, 72, 74, 1, 72, 74, 1, 75, 71, 1, 77, 69, 1, 79, 68, 1, 74, 74, 1,
   68, 79, 1, 69, 77, 1, 71, 75, 1, 74, 72, 1, 74, 72, 1, 74, 72, 1, 74, 72, 1, 72, 74, 1, 74, 72,
   1, 76, 71, 1, 74, 73, 1, 72, 74, 1, 77, 71, 1, 79, 70, 1, 68, 76, 1, 68, 76, 1, 80, 70, 1, 70,
   75, 1, 75, 73, 1, 72, 74, 1, 75, 73, 1, 78, 72, 1, 75, 73, 1, 72, 74, 1, 79, 72, 1, 72, 74, 1,
   72, 74, 1, 72, 74, 1, 72, 74, 1, 76, 73, 1, 72, 74, 1, 77, 73, 1, 72, 74, 1, 77, 73, 1, 72, 74,
   1, 48, 79, 2, 39, 82, 4, 32, 84, 6, 30, 83, 9, 22, 88, 10, 19, 88, 13, 15]
theorem n48b1_1 : Row (2 * 48 - 1) 253 (1 * ((48 - 1) * (3 * 48 + 2))) n48b1G n48b1A1 n48b1Q1 := by
  decide +kernel
theorem n48b1_s1 : 2 * (∑ i ∈ range 253, per 253 n48b1A1 i) + 1 ≤ (2 * 48 ^ 2 - 1) * 253 * 1 := by
  decide +kernel

theorem case_n48b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 48 (t * ((48 - 1) * (3 * 48 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 48 253 1 1 (by norm_num) (by norm_num) (by norm_num) n48b1_1 n48b1_1
      (Nat.le_of_succ_le n48b1_s1) n48b1_s1 c

/-! ### r = 49, period 253 -/
def n49b1G : List ℕ :=
  [69, 27, 27, 70, 27, 28, 69, 28, 25, 72, 25, 24, 73, 24, 23, 74, 23, 23, 72, 25, 21, 76, 21, 16,
   79, 18, 14, 80, 17, 7, 81, 16, 11, 80, 17, 15, 77, 20, 9, 76, 21, 3, 76, 21, 2, 76, 21, 5, 75,
   22, 8, 74, 23, 11, 74, 23, 18, 72, 25, 21, 69, 28, 16, 71, 26, 22, 67, 30, 17, 68, 29, 19, 67,
   30, 21, 66, 31, 23, 65, 32, 25, 65, 32, 30, 64, 33, 35, 62, 35, 37, 59, 38, 33, 58, 39, 29, 58,
   39, 28, 57, 40, 27, 56, 41, 26, 58, 39, 34, 57, 40, 42, 54, 43, 43, 50, 47, 36, 48, 49, 25, 49,
   48, 20, 45, 52, 6, 48, 48, 6, 52, 45, 20, 48, 49, 25, 49, 48, 36, 47, 50, 43, 43, 54, 42, 40,
   57, 34, 39, 58, 26, 41, 56, 27, 40, 57, 28, 39, 58, 29, 39, 58, 33, 38, 59, 37, 35, 62, 35, 33,
   64, 30, 32, 65, 25, 32, 65, 23, 31, 66, 21, 30, 67, 19, 29, 68, 17, 30, 67, 22, 26, 71, 16, 28,
   69, 21, 25, 72, 18, 23, 74, 11, 23, 74, 8, 22, 75, 5, 21, 76, 2, 21, 76, 3, 21, 76, 9, 20, 77,
   15, 17, 80, 11, 16, 81, 7, 17, 80, 14, 18, 79, 16, 21, 76, 21, 25, 72, 23, 23, 74, 23, 24, 73,
   24, 25, 72, 25, 28, 69, 28, 27, 70, 27, 27]
def n49b1A1 : List ℕ :=
  [6286, 479, 405, 6283, 554, 336, 6274, 633, 268, 6262, 709, 210, 6242, 786, 157, 6216, 863, 111,
   6183, 944, 63, 6148, 1022, 31, 6101, 1098, 14, 6041, 1173, 7, 5973, 1246, 11, 5896, 1319, 15,
   5819, 1394, 9, 5750, 1469, 3, 5681, 1543, 2, 5608, 1616, 5, 5532, 1689, 8, 5456, 1762, 11,
   5380, 1834, 18, 5301, 1907, 21, 5225, 1982, 16, 5155, 2054, 22, 5077, 2129, 17, 5007, 2202, 19,
   4932, 2275, 21, 4857, 2348, 23, 4782, 2421, 25, 4707, 2493, 30, 4630, 2565, 35, 4553, 2638, 37,
   4478, 2713, 33, 4407, 2788, 29, 4336, 2862, 28, 4263, 2936, 27, 4190, 3010, 26, 4117, 3080, 34,
   4039, 3150, 42, 3961, 3223, 43, 3887, 3300, 36, 3817, 3379, 25, 3749, 3455, 20, 3678, 3536, 6,
   3611, 3611, 6, 3536, 3678, 20, 3455, 3749, 25, 3379, 3817, 36, 3300, 3887, 43, 3223, 3961, 42,
   3150, 4039, 34, 3080, 4117, 26, 3010, 4190, 27, 2936, 4263, 28, 2862, 4336, 29, 2788, 4407, 33,
   2713, 4478, 37, 2638, 4553, 35, 2565, 4630, 30, 2493, 4707, 25, 2421, 4782, 23, 2348, 4857, 21,
   2275, 4932, 19, 2202, 5007, 17, 2129, 5077, 22, 2054, 5155, 16, 1982, 5225, 21, 1907, 5301, 18,
   1834, 5380, 11, 1762, 5456, 8, 1689, 5532, 5, 1616, 5608, 2, 1543, 5681, 3, 1469, 5750, 9,
   1394, 5819, 15, 1319, 5896, 11, 1246, 5973, 7, 1173, 6041, 14, 1098, 6101, 31, 1022, 6148, 63,
   944, 6183, 111, 863, 6216, 157, 786, 6242, 210, 709, 6262, 268, 633, 6274, 336, 554, 6283, 405,
   479]
def n49b1Q1 : List ℕ :=
  [92, 18, 15, 90, 21, 12, 91, 23, 11, 87, 29, 9, 86, 33, 7, 84, 38, 5, 86, 38, 3, 81, 49, 2, 78,
   61, 1, 76, 69, 1, 74, 78, 1, 74, 78, 1, 76, 70, 1, 76, 70, 1, 75, 74, 1, 74, 77, 1, 74, 77, 1,
   74, 77, 1, 73, 80, 1, 74, 77, 1, 76, 71, 1, 73, 79, 1, 76, 71, 1, 74, 76, 1, 74, 76, 1, 74, 76,
   1, 74, 76, 1, 73, 78, 1, 73, 78, 1, 74, 76, 1, 76, 72, 1, 76, 72, 1, 75, 74, 1, 75, 74, 1, 75,
   74, 1, 71, 79, 1, 71, 79, 1, 74, 75, 1, 78, 71, 1, 80, 69, 1, 77, 72, 1, 82, 68, 1, 76, 76, 1,
   68, 82, 1, 72, 77, 1, 69, 80, 1, 71, 78, 1, 75, 74, 1, 79, 71, 1, 79, 71, 1, 74, 75, 1, 74, 75,
   1, 74, 75, 1, 72, 76, 1, 72, 76, 1, 76, 74, 1, 78, 73, 1, 78, 73, 1, 76, 74, 1, 76, 74, 1, 76,
   74, 1, 76, 74, 1, 71, 76, 1, 79, 73, 1, 71, 76, 1, 77, 74, 1, 80, 73, 1, 77, 74, 1, 77, 74, 1,
   77, 74, 1, 74, 75, 1, 70, 76, 1, 70, 76, 1, 78, 74, 1, 78, 74, 1, 69, 76, 1, 61, 78, 2, 49, 81,
   3, 38, 86, 5, 38, 84, 7, 33, 86, 9, 29, 87, 11, 23, 91, 12, 21, 90, 15, 18]
theorem n49b1_1 : Row (2 * 49 - 1) 253 (1 * ((49 - 1) * (3 * 49 + 2))) n49b1G n49b1A1 n49b1Q1 := by
  decide +kernel
theorem n49b1_s1 : 2 * (∑ i ∈ range 253, per 253 n49b1A1 i) + 1 ≤ (2 * 49 ^ 2 - 1) * 253 * 1 := by
  decide +kernel

theorem case_n49b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 49 (t * ((49 - 1) * (3 * 49 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 49 253 1 1 (by norm_num) (by norm_num) (by norm_num) n49b1_1 n49b1_1
      (Nat.le_of_succ_le n49b1_s1) n49b1_s1 c

/-! ### r = 50, period 265 -/
def n50b1G : List ℕ :=
  [79, 20, 25, 74, 25, 24, 75, 24, 20, 79, 20, 21, 78, 21, 20, 77, 22, 18, 80, 19, 18, 81, 18, 14,
   84, 15, 10, 83, 16, 13, 81, 18, 2, 83, 16, 6, 83, 16, 15, 80, 19, 13, 79, 20, 11, 78, 21, 9,
   77, 22, 7, 78, 21, 14, 77, 22, 21, 75, 24, 23, 74, 25, 25, 73, 26, 27, 71, 28, 25, 70, 29, 23,
   69, 30, 21, 68, 31, 19, 69, 30, 25, 68, 31, 31, 62, 37, 20, 66, 33, 26, 64, 35, 29, 63, 36, 31,
   62, 37, 33, 61, 38, 35, 60, 39, 37, 59, 40, 39, 55, 44, 32, 57, 42, 34, 56, 43, 36, 55, 44, 38,
   54, 45, 40, 49, 50, 30, 49, 50, 22, 47, 52, 11, 49, 49, 11, 52, 47, 22, 50, 49, 30, 50, 49, 40,
   45, 54, 38, 44, 55, 36, 43, 56, 34, 42, 57, 32, 44, 55, 39, 40, 59, 37, 39, 60, 35, 38, 61, 33,
   37, 62, 31, 36, 63, 29, 35, 64, 26, 33, 66, 20, 37, 62, 31, 31, 68, 25, 30, 69, 19, 31, 68, 21,
   30, 69, 23, 29, 70, 25, 28, 71, 27, 26, 73, 25, 25, 74, 23, 24, 75, 21, 22, 77, 14, 21, 78, 7,
   22, 77, 9, 21, 78, 11, 20, 79, 13, 19, 80, 15, 16, 83, 6, 16, 83, 2, 18, 81, 13, 16, 83, 10,
   15, 84, 14, 18, 81, 18, 19, 80, 18, 22, 77, 20, 21, 78, 21, 20, 79, 20, 24, 75, 24, 25, 74, 25,
   20]
def n50b1A1 : List ℕ :=
  [6663, 435, 372, 6656, 510, 303, 6648, 586, 239, 6635, 658, 188, 6611, 734, 138, 6583, 813, 89,
   6551, 890, 54, 6507, 968, 27, 6455, 1043, 20, 6387, 1118, 13, 6318, 1195, 2, 6252, 1270, 6,
   6173, 1344, 15, 6090, 1420, 13, 6016, 1496, 11, 5942, 1572, 9, 5868, 1648, 7, 5794, 1722, 14,
   5713, 1796, 21, 5632, 1871, 23, 5555, 1946, 25, 5478, 2021, 27, 5401, 2097, 25, 5327, 2173, 23,
   5253, 2249, 21, 5179, 2325, 19, 5105, 2398, 25, 5026, 2471, 31, 4947, 2550, 20, 4879, 2623, 26,
   4800, 2697, 29, 4723, 2771, 31, 4647, 2845, 33, 4571, 2919, 35, 4495, 2993, 37, 4419, 3067, 39,
   4343, 3145, 32, 4272, 3219, 34, 4196, 3293, 36, 4120, 3367, 38, 4044, 3441, 40, 3968, 3521, 30,
   3898, 3600, 22, 3827, 3681, 11, 3757, 3757, 11, 3681, 3827, 22, 3600, 3898, 30, 3521, 3968, 40,
   3441, 4044, 38, 3367, 4120, 36, 3293, 4196, 34, 3219, 4272, 32, 3145, 4343, 39, 3067, 4419, 37,
   2993, 4495, 35, 2919, 4571, 33, 2845, 4647, 31, 2771, 4723, 29, 2697, 4800, 26, 2623, 4879, 20,
   2550, 4947, 31, 2471, 5026, 25, 2398, 5105, 19, 2325, 5179, 21, 2249, 5253, 23, 2173, 5327, 25,
   2097, 5401, 27, 2021, 5478, 25, 1946, 5555, 23, 1871, 5632, 21, 1796, 5713, 14, 1722, 5794, 7,
   1648, 5868, 9, 1572, 5942, 11, 1496, 6016, 13, 1420, 6090, 15, 1344, 6173, 6, 1270, 6252, 2,
   1195, 6318, 13, 1118, 6387, 20, 1043, 6455, 27, 968, 6507, 54, 890, 6551, 89, 813, 6583, 138,
   734, 6611, 188, 658, 6635, 239, 586, 6648, 303, 510, 6656, 372, 435]
def n50b1Q1 : List ℕ :=
  [85, 22, 15, 90, 21, 13, 89, 25, 12, 84, 33, 9, 85, 35, 7, 86, 37, 5, 82, 47, 3, 81, 54, 2, 77,
   70, 2, 77, 70, 1, 78, 67, 1, 76, 80, 1, 75, 84, 1, 77, 75, 1, 77, 75, 1, 77, 75, 1, 77, 75, 1,
   75, 82, 1, 75, 82, 1, 76, 78, 1, 76, 78, 1, 76, 78, 1, 77, 75, 1, 77, 75, 1, 77, 75, 1, 77, 75,
   1, 74, 80, 1, 74, 80, 1, 80, 69, 1, 74, 80, 1, 75, 78, 1, 75, 77, 1, 75, 77, 1, 75, 77, 1, 75,
   77, 1, 75, 77, 1, 79, 72, 1, 75, 77, 1, 75, 77, 1, 75, 77, 1, 75, 77, 1, 81, 71, 1, 80, 72, 1,
   82, 71, 1, 77, 77, 1, 71, 82, 1, 72, 80, 1, 71, 81, 1, 77, 75, 1, 77, 75, 1, 77, 75, 1, 77, 75,
   1, 72, 79, 1, 77, 75, 1, 77, 75, 1, 77, 75, 1, 77, 75, 1, 77, 75, 1, 78, 75, 1, 80, 74, 1, 69,
   80, 1, 80, 74, 1, 80, 74, 1, 75, 77, 1, 75, 77, 1, 75, 77, 1, 75, 77, 1, 78, 76, 1, 78, 76, 1,
   78, 76, 1, 82, 75, 1, 82, 75, 1, 75, 77, 1, 75, 77, 1, 75, 77, 1, 75, 77, 1, 84, 75, 1, 80, 76,
   1, 67, 78, 1, 70, 77, 2, 70, 77, 2, 54, 81, 3, 47, 82, 5, 37, 86, 7, 35, 85, 9, 33, 84, 12, 25,
   89, 13, 21, 90, 15, 22]
theorem n50b1_1 : Row (2 * 50 - 1) 265 (1 * ((50 - 1) * (3 * 50 + 2))) n50b1G n50b1A1 n50b1Q1 := by
  decide +kernel
theorem n50b1_s1 : 2 * (∑ i ∈ range 265, per 265 n50b1A1 i) + 1 ≤ (2 * 50 ^ 2 - 1) * 265 * 1 := by
  decide +kernel

theorem case_n50b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 50 (t * ((50 - 1) * (3 * 50 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 50 265 1 1 (by norm_num) (by norm_num) (by norm_num) n50b1_1 n50b1_1
      (Nat.le_of_succ_le n50b1_s1) n50b1_s1 c

/-! ### r = 51, period 271 -/
def n51b1G : List ℕ :=
  [79, 22, 23, 78, 23, 23, 78, 23, 20, 81, 20, 21, 80, 21, 20, 81, 20, 20, 81, 20, 19, 82, 19, 15,
   81, 20, 16, 85, 16, 9, 84, 17, 2, 84, 17, 1, 84, 17, 5, 83, 18, 9, 82, 19, 13, 79, 22, 7, 79,
   22, 6, 79, 22, 9, 78, 23, 12, 78, 23, 19, 77, 24, 26, 74, 27, 25, 72, 29, 20, 74, 27, 26, 72,
   29, 28, 69, 32, 23, 70, 31, 25, 69, 32, 27, 68, 33, 29, 66, 35, 28, 64, 37, 24, 63, 38, 20, 63,
   38, 19, 62, 39, 18, 61, 40, 17, 60, 41, 16, 63, 38, 28, 61, 40, 37, 57, 44, 36, 56, 45, 35, 55,
   46, 34, 54, 47, 33, 52, 49, 28, 51, 50, 23, 47, 54, 9, 50, 50, 9, 54, 47, 23, 50, 51, 28, 49,
   52, 33, 47, 54, 34, 46, 55, 35, 45, 56, 36, 44, 57, 37, 40, 61, 28, 38, 63, 16, 41, 60, 17, 40,
   61, 18, 39, 62, 19, 38, 63, 20, 38, 63, 24, 37, 64, 28, 35, 66, 29, 33, 68, 27, 32, 69, 25, 31,
   70, 23, 32, 69, 28, 29, 72, 26, 27, 74, 20, 29, 72, 25, 27, 74, 26, 24, 77, 19, 23, 78, 12, 23,
   78, 9, 22, 79, 6, 22, 79, 7, 22, 79, 13, 19, 82, 9, 18, 83, 5, 17, 84, 1, 17, 84, 2, 17, 84, 9,
   16, 85, 16, 20, 81, 15, 19, 82, 19, 20, 81, 20, 20, 81, 20, 21, 80, 21, 20, 81, 20, 23, 78, 23,
   23, 78, 23, 22]
def n51b1A1 : List ℕ :=
  [6928, 455, 388, 6924, 527, 322, 6915, 602, 260, 6901, 675, 208, 6877, 751, 158, 6849, 828, 115,
   6813, 907, 76, 6771, 986, 45, 6722, 1066, 16, 6669, 1144, 9, 6598, 1222, 2, 6527, 1299, 1,
   6451, 1375, 5, 6371, 1451, 9, 6291, 1527, 13, 6211, 1605, 7, 6139, 1682, 6, 6063, 1758, 9,
   5984, 1834, 12, 5905, 1909, 19, 5823, 1984, 26, 5741, 2061, 25, 5665, 2139, 20, 5592, 2214, 26,
   5511, 2290, 28, 5433, 2368, 23, 5360, 2444, 25, 5282, 2520, 27, 5204, 2596, 29, 5126, 2673, 28,
   5050, 2751, 24, 4976, 2829, 20, 4902, 2906, 19, 4826, 2983, 18, 4750, 3060, 17, 4674, 3137, 16,
   4598, 3209, 28, 4514, 3282, 37, 4432, 3359, 36, 4356, 3436, 35, 4280, 3513, 34, 4204, 3590, 33,
   4128, 3669, 28, 4054, 3748, 23, 3980, 3832, 9, 3910, 3910, 9, 3832, 3980, 23, 3748, 4054, 28,
   3669, 4128, 33, 3590, 4204, 34, 3513, 4280, 35, 3436, 4356, 36, 3359, 4432, 37, 3282, 4514, 28,
   3209, 4598, 16, 3137, 4674, 17, 3060, 4750, 18, 2983, 4826, 19, 2906, 4902, 20, 2829, 4976, 24,
   2751, 5050, 28, 2673, 5126, 29, 2596, 5204, 27, 2520, 5282, 25, 2444, 5360, 23, 2368, 5433, 28,
   2290, 5511, 26, 2214, 5592, 20, 2139, 5665, 25, 2061, 5741, 26, 1984, 5823, 19, 1909, 5905, 12,
   1834, 5984, 9, 1758, 6063, 6, 1682, 6139, 7, 1605, 6211, 13, 1527, 6291, 9, 1451, 6371, 5,
   1375, 6451, 1, 1299, 6527, 2, 1222, 6598, 9, 1144, 6669, 16, 1066, 6722, 45, 986, 6771, 76,
   907, 6813, 115, 828, 6849, 158, 751, 6877, 208, 675, 6901, 260, 602, 6915, 322, 527, 6924, 388,
   455]
def n51b1Q1 : List ℕ :=
  [88, 21, 17, 89, 23, 14, 89, 27, 13, 86, 34, 10, 86, 36, 8, 85, 42, 6, 85, 46, 4, 83, 52, 3, 83,
   54, 1, 79, 72, 1, 79, 72, 1, 78, 77, 1, 77, 81, 1, 77, 81, 1, 77, 81, 1, 79, 73, 1, 78, 77, 1,
   77, 80, 1, 77, 80, 1, 76, 83, 1, 76, 83, 1, 78, 77, 1, 79, 74, 1, 76, 82, 1, 77, 79, 1, 79, 74,
   1, 77, 79, 1, 77, 79, 1, 77, 79, 1, 78, 77, 1, 79, 75, 1, 79, 75, 1, 78, 77, 1, 78, 77, 1, 78,
   77, 1, 78, 77, 1, 73, 85, 1, 74, 83, 1, 78, 77, 1, 78, 77, 1, 78, 77, 1, 78, 77, 1, 80, 75, 1,
   80, 75, 1, 85, 71, 1, 79, 79, 1, 71, 85, 1, 75, 80, 1, 75, 80, 1, 77, 78, 1, 77, 78, 1, 77, 78,
   1, 77, 78, 1, 83, 74, 1, 85, 73, 1, 77, 78, 1, 77, 78, 1, 77, 78, 1, 77, 78, 1, 75, 79, 1, 75,
   79, 1, 77, 78, 1, 79, 77, 1, 79, 77, 1, 79, 77, 1, 74, 79, 1, 79, 77, 1, 82, 76, 1, 74, 79, 1,
   77, 78, 1, 83, 76, 1, 83, 76, 1, 80, 77, 1, 80, 77, 1, 77, 78, 1, 73, 79, 1, 81, 77, 1, 81, 77,
   1, 81, 77, 1, 77, 78, 1, 72, 79, 1, 72, 79, 1, 54, 83, 3, 52, 83, 4, 46, 85, 6, 42, 85, 8, 36,
   86, 10, 34, 86, 13, 27, 89, 14, 23, 89, 17, 21]
theorem n51b1_1 : Row (2 * 51 - 1) 271 (1 * ((51 - 1) * (3 * 51 + 2))) n51b1G n51b1A1 n51b1Q1 := by
  decide +kernel
theorem n51b1_s1 : 2 * (∑ i ∈ range 271, per 271 n51b1A1 i) + 1 ≤ (2 * 51 ^ 2 - 1) * 271 * 1 := by
  decide +kernel

theorem case_n51b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 51 (t * ((51 - 1) * (3 * 51 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 51 271 1 1 (by norm_num) (by norm_num) (by norm_num) n51b1_1 n51b1_1
      (Nat.le_of_succ_le n51b1_s1) n51b1_s1 c

/-! ### r = 52, period 277 -/
def n52b1G : List ℕ :=
  [79, 24, 22, 81, 22, 24, 79, 24, 22, 81, 22, 21, 82, 21, 22, 81, 22, 20, 81, 22, 16, 87, 16, 13,
   87, 16, 1, 90, 13, 13, 85, 18, 1, 87, 16, 5, 85, 18, 3, 85, 18, 6, 84, 19, 9, 82, 21, 7, 81,
   22, 5, 80, 23, 3, 81, 22, 10, 78, 25, 8, 78, 25, 10, 77, 26, 12, 76, 27, 14, 74, 29, 12, 73,
   30, 10, 72, 31, 8, 74, 29, 17, 70, 33, 15, 69, 34, 13, 67, 36, 8, 66, 37, 3, 69, 34, 12, 66,
   37, 14, 66, 37, 20, 61, 42, 13, 64, 39, 18, 63, 40, 23, 60, 43, 21, 59, 44, 19, 60, 43, 24, 57,
   46, 22, 58, 45, 27, 55, 48, 25, 54, 49, 23, 53, 50, 21, 46, 57, 1, 51, 51, 1, 57, 46, 21, 50,
   53, 23, 49, 54, 25, 48, 55, 27, 45, 58, 22, 46, 57, 24, 43, 60, 19, 44, 59, 21, 43, 60, 23, 40,
   63, 18, 39, 64, 13, 42, 61, 20, 37, 66, 14, 37, 66, 12, 34, 69, 3, 37, 66, 8, 36, 67, 13, 34,
   69, 15, 33, 70, 17, 29, 74, 8, 31, 72, 10, 30, 73, 12, 29, 74, 14, 27, 76, 12, 26, 77, 10, 25,
   78, 8, 25, 78, 10, 22, 81, 3, 23, 80, 5, 22, 81, 7, 21, 82, 9, 19, 84, 6, 18, 85, 3, 18, 85, 5,
   16, 87, 1, 18, 85, 13, 13, 90, 1, 16, 87, 13, 16, 87, 16, 22, 81, 20, 22, 81, 22, 21, 82, 21,
   22, 81, 22, 24, 79, 24, 22, 81, 22, 24]
def n52b1A1 : List ℕ :=
  [7258, 446, 373, 7256, 519, 307, 7245, 598, 240, 7231, 677, 181, 7209, 756, 129, 7179, 839, 79,
   7144, 924, 32, 7104, 1004, 13, 7042, 1084, 1, 6974, 1161, 13, 6885, 1241, 1, 6817, 1319, 5,
   6735, 1398, 3, 6658, 1476, 6, 6577, 1554, 9, 6496, 1633, 7, 6419, 1712, 5, 6342, 1791, 3, 6265,
   1868, 10, 6181, 1947, 8, 6104, 2025, 10, 6024, 2103, 12, 5944, 2181, 14, 5864, 2260, 12, 5787,
   2339, 10, 5710, 2418, 8, 5633, 2494, 17, 5548, 2573, 15, 5471, 2652, 13, 5394, 2732, 8, 5319,
   2812, 3, 5244, 2887, 12, 5160, 2965, 14, 5080, 3041, 20, 4998, 3122, 13, 4924, 3198, 18, 4843,
   3274, 23, 4762, 3353, 21, 4685, 3432, 19, 4608, 3508, 24, 4527, 3587, 22, 4450, 3663, 27, 4369,
   3742, 25, 4292, 3821, 23, 4215, 3900, 21, 4138, 3989, 1, 4069, 4069, 1, 3989, 4138, 21, 3900,
   4215, 23, 3821, 4292, 25, 3742, 4369, 27, 3663, 4450, 22, 3587, 4527, 24, 3508, 4608, 19, 3432,
   4685, 21, 3353, 4762, 23, 3274, 4843, 18, 3198, 4924, 13, 3122, 4998, 20, 3041, 5080, 14, 2965,
   5160, 12, 2887, 5244, 3, 2812, 5319, 8, 2732, 5394, 13, 2652, 5471, 15, 2573, 5548, 17, 2494,
   5633, 8, 2418, 5710, 10, 2339, 5787, 12, 2260, 5864, 14, 2181, 5944, 12, 2103, 6024, 10, 2025,
   6104, 8, 1947, 6181, 10, 1868, 6265, 3, 1791, 6342, 5, 1712, 6419, 7, 1633, 6496, 9, 1554,
   6577, 6, 1476, 6658, 3, 1398, 6735, 5, 1319, 6817, 1, 1241, 6885, 13, 1161, 6974, 1, 1084,
   7042, 13, 1004, 7104, 32, 924, 7144, 79, 839, 7179, 129, 756, 7209, 181, 677, 7231, 240, 598,
   7245, 307, 519, 7256, 373, 446]
def n52b1Q1 : List ℕ :=
  [92, 19, 17, 90, 24, 13, 92, 25, 11, 90, 31, 9, 88, 36, 6, 89, 39, 4, 89, 42, 2, 82, 63, 1, 81,
   68, 1, 78, 90, 1, 81, 69, 1, 79, 83, 1, 80, 78, 1, 79, 82, 1, 79, 82, 1, 80, 78, 1, 80, 78, 1,
   80, 78, 1, 78, 85, 1, 80, 78, 1, 79, 81, 1, 79, 81, 1, 79, 81, 1, 80, 78, 1, 80, 78, 1, 80, 78,
   1, 77, 86, 1, 80, 78, 1, 80, 78, 1, 81, 76, 1, 81, 76, 1, 76, 85, 1, 79, 81, 1, 77, 83, 1, 82,
   75, 1, 77, 82, 1, 77, 82, 1, 80, 78, 1, 80, 78, 1, 77, 82, 1, 80, 78, 1, 77, 82, 1, 80, 78, 1,
   80, 78, 1, 80, 78, 1, 90, 70, 1, 80, 80, 1, 70, 90, 1, 78, 80, 1, 78, 80, 1, 78, 80, 1, 82, 77,
   1, 78, 80, 1, 82, 77, 1, 78, 80, 1, 78, 80, 1, 82, 77, 1, 82, 77, 1, 75, 82, 1, 83, 77, 1, 81,
   79, 1, 85, 76, 1, 76, 81, 1, 76, 81, 1, 78, 80, 1, 78, 80, 1, 86, 77, 1, 78, 80, 1, 78, 80, 1,
   78, 80, 1, 81, 79, 1, 81, 79, 1, 81, 79, 1, 78, 80, 1, 85, 78, 1, 78, 80, 1, 78, 80, 1, 78, 80,
   1, 82, 79, 1, 82, 79, 1, 78, 80, 1, 83, 79, 1, 69, 81, 1, 90, 78, 1, 68, 81, 1, 63, 82, 2, 42,
   89, 4, 39, 89, 6, 36, 88, 9, 31, 90, 11, 25, 92, 13, 24, 90, 17, 19]
theorem n52b1_1 : Row (2 * 52 - 1) 277 (1 * ((52 - 1) * (3 * 52 + 2))) n52b1G n52b1A1 n52b1Q1 := by
  decide +kernel
theorem n52b1_s1 : 2 * (∑ i ∈ range 277, per 277 n52b1A1 i) + 1 ≤ (2 * 52 ^ 2 - 1) * 277 * 1 := by
  decide +kernel

theorem case_n52b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 52 (t * ((52 - 1) * (3 * 52 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 52 277 1 1 (by norm_num) (by norm_num) (by norm_num) n52b1_1 n52b1_1
      (Nat.le_of_succ_le n52b1_s1) n52b1_s1 c

/-! ### r = 53, period 277 -/
def n53b1G : List ℕ :=
  [76, 29, 28, 76, 29, 30, 75, 30, 24, 81, 24, 28, 77, 28, 23, 82, 23, 22, 83, 22, 17, 84, 21, 17,
   87, 18, 16, 88, 17, 9, 87, 18, 2, 88, 17, 6, 87, 18, 10, 87, 18, 19, 84, 21, 18, 84, 21, 21,
   81, 24, 15, 82, 23, 18, 81, 24, 21, 80, 25, 24, 79, 26, 27, 76, 29, 22, 75, 30, 17, 77, 28, 23,
   75, 30, 25, 72, 33, 20, 73, 32, 22, 72, 33, 24, 71, 34, 26, 71, 34, 31, 70, 35, 36, 68, 37, 38,
   67, 38, 40, 64, 41, 36, 63, 42, 32, 63, 42, 31, 62, 43, 30, 61, 44, 29, 63, 42, 37, 62, 43, 45,
   59, 46, 46, 58, 47, 47, 52, 53, 34, 52, 53, 23, 53, 52, 18, 48, 57, 1, 51, 51, 1, 57, 48, 18,
   52, 53, 23, 53, 52, 34, 53, 52, 47, 47, 58, 46, 46, 59, 45, 43, 62, 37, 42, 63, 29, 44, 61, 30,
   43, 62, 31, 42, 63, 32, 42, 63, 36, 41, 64, 40, 38, 67, 38, 37, 68, 36, 35, 70, 31, 34, 71, 26,
   34, 71, 24, 33, 72, 22, 32, 73, 20, 33, 72, 25, 30, 75, 23, 28, 77, 17, 30, 75, 22, 29, 76, 27,
   26, 79, 24, 25, 80, 21, 24, 81, 18, 23, 82, 15, 24, 81, 21, 21, 84, 18, 21, 84, 19, 18, 87, 10,
   18, 87, 6, 17, 88, 2, 18, 87, 9, 17, 88, 16, 18, 87, 17, 21, 84, 17, 22, 83, 22, 23, 82, 23,
   28, 77, 28, 24, 81, 24, 30, 75, 30, 29, 76, 28, 29]
def n53b1A1 : List ℕ :=
  [7436, 517, 437, 7434, 599, 360, 7425, 686, 284, 7414, 766, 224, 7390, 854, 159, 7366, 937, 110,
   7330, 1021, 68, 7287, 1104, 34, 7236, 1186, 16, 7171, 1267, 9, 7097, 1348, 2, 7023, 1427, 6,
   6940, 1506, 10, 6857, 1584, 19, 6770, 1664, 18, 6691, 1743, 21, 6609, 1824, 15, 6534, 1903, 18,
   6452, 1982, 21, 6370, 2061, 24, 6288, 2140, 27, 6206, 2221, 22, 6130, 2302, 17, 6054, 2380, 23,
   5970, 2459, 25, 5889, 2540, 20, 5813, 2619, 22, 5732, 2698, 24, 5651, 2777, 26, 5570, 2855, 31,
   5487, 2933, 36, 5404, 3012, 38, 5323, 3091, 40, 5242, 3172, 36, 5165, 3253, 32, 5088, 3333, 31,
   5009, 3413, 30, 4930, 3493, 29, 4851, 3569, 37, 4767, 3645, 45, 4683, 3724, 46, 4603, 3803, 47,
   4523, 3889, 34, 4450, 3974, 23, 4376, 4056, 18, 4299, 4145, 1, 4227, 4227, 1, 4145, 4299, 18,
   4056, 4376, 23, 3974, 4450, 34, 3889, 4523, 47, 3803, 4603, 46, 3724, 4683, 45, 3645, 4767, 37,
   3569, 4851, 29, 3493, 4930, 30, 3413, 5009, 31, 3333, 5088, 32, 3253, 5165, 36, 3172, 5242, 40,
   3091, 5323, 38, 3012, 5404, 36, 2933, 5487, 31, 2855, 5570, 26, 2777, 5651, 24, 2698, 5732, 22,
   2619, 5813, 20, 2540, 5889, 25, 2459, 5970, 23, 2380, 6054, 17, 2302, 6130, 22, 2221, 6206, 27,
   2140, 6288, 24, 2061, 6370, 21, 1982, 6452, 18, 1903, 6534, 15, 1824, 6609, 21, 1743, 6691, 18,
   1664, 6770, 19, 1584, 6857, 10, 1506, 6940, 6, 1427, 7023, 2, 1348, 7097, 9, 1267, 7171, 16,
   1186, 7236, 34, 1104, 7287, 68, 1021, 7330, 110, 937, 7366, 159, 854, 7390, 224, 766, 7414,
   284, 686, 7425, 360, 599, 7434, 437, 517]
def n53b1Q1 : List ℕ :=
  [98, 18, 16, 98, 21, 12, 99, 23, 12, 92, 32, 8, 96, 31, 7, 90, 41, 5, 89, 47, 4, 87, 53, 2, 84,
   66, 1, 82, 75, 1, 82, 75, 1, 80, 84, 1, 80, 84, 1, 79, 88, 1, 81, 80, 1, 80, 83, 1, 82, 76, 1,
   80, 83, 1, 80, 83, 1, 80, 83, 1, 80, 83, 1, 82, 77, 1, 82, 77, 1, 79, 85, 1, 80, 82, 1, 82, 77,
   1, 80, 82, 1, 80, 82, 1, 80, 82, 1, 79, 84, 1, 79, 84, 1, 80, 82, 1, 80, 82, 1, 82, 78, 1, 82,
   78, 1, 81, 80, 1, 81, 80, 1, 81, 80, 1, 77, 85, 1, 77, 85, 1, 80, 81, 1, 80, 81, 1, 87, 74, 1,
   86, 75, 1, 83, 78, 1, 90, 73, 1, 83, 83, 1, 73, 90, 1, 78, 83, 1, 75, 86, 1, 74, 87, 1, 81, 80,
   1, 81, 80, 1, 85, 77, 1, 85, 77, 1, 80, 81, 1, 80, 81, 1, 80, 81, 1, 78, 82, 1, 78, 82, 1, 82,
   80, 1, 82, 80, 1, 84, 79, 1, 84, 79, 1, 82, 80, 1, 82, 80, 1, 82, 80, 1, 77, 82, 1, 82, 80, 1,
   85, 79, 1, 77, 82, 1, 77, 82, 1, 83, 80, 1, 83, 80, 1, 83, 80, 1, 83, 80, 1, 76, 82, 1, 83, 80,
   1, 80, 81, 1, 88, 79, 1, 84, 80, 1, 84, 80, 1, 75, 82, 1, 75, 82, 1, 66, 84, 2, 53, 87, 4, 47,
   89, 5, 41, 90, 7, 31, 96, 8, 32, 92, 12, 23, 99, 12, 21, 98, 16, 18]
theorem n53b1_1 : Row (2 * 53 - 1) 277 (1 * ((53 - 1) * (3 * 53 + 2))) n53b1G n53b1A1 n53b1Q1 := by
  decide +kernel
theorem n53b1_s1 : 2 * (∑ i ∈ range 277, per 277 n53b1A1 i) + 1 ≤ (2 * 53 ^ 2 - 1) * 277 * 1 := by
  decide +kernel

theorem case_n53b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 53 (t * ((53 - 1) * (3 * 53 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 53 277 1 1 (by norm_num) (by norm_num) (by norm_num) n53b1_1 n53b1_1
      (Nat.le_of_succ_le n53b1_s1) n53b1_s1 c

/-! ### r = 54, period 283 -/
def n54b1G : List ℕ :=
  [78, 29, 29, 77, 30, 30, 77, 30, 28, 79, 28, 29, 78, 29, 23, 84, 23, 21, 86, 21, 15, 88, 19, 17,
   90, 17, 5, 93, 14, 16, 88, 19, 5, 90, 17, 9, 88, 19, 7, 88, 19, 10, 86, 21, 8, 85, 22, 6, 84,
   23, 4, 83, 24, 2, 84, 23, 9, 83, 24, 16, 81, 26, 18, 80, 27, 20, 79, 28, 22, 77, 30, 20, 76,
   31, 18, 75, 32, 16, 73, 34, 11, 72, 35, 6, 74, 33, 11, 74, 33, 21, 69, 38, 16, 71, 36, 22, 70,
   37, 28, 68, 39, 30, 64, 43, 23, 67, 40, 28, 65, 42, 30, 64, 43, 32, 63, 44, 34, 62, 45, 36, 61,
   46, 38, 60, 47, 40, 59, 48, 42, 57, 50, 40, 54, 53, 32, 53, 54, 24, 51, 56, 13, 53, 53, 13, 56,
   51, 24, 54, 53, 32, 53, 54, 40, 50, 57, 42, 48, 59, 40, 47, 60, 38, 46, 61, 36, 45, 62, 34, 44,
   63, 32, 43, 64, 30, 42, 65, 28, 40, 67, 23, 43, 64, 30, 39, 68, 28, 37, 70, 22, 36, 71, 16, 38,
   69, 21, 33, 74, 11, 33, 74, 6, 35, 72, 11, 34, 73, 16, 32, 75, 18, 31, 76, 20, 30, 77, 22, 28,
   79, 20, 27, 80, 18, 26, 81, 16, 24, 83, 9, 23, 84, 2, 24, 83, 4, 23, 84, 6, 22, 85, 8, 21, 86,
   10, 19, 88, 7, 19, 88, 9, 17, 90, 5, 19, 88, 16, 14, 93, 5, 17, 90, 17, 19, 88, 15, 21, 86, 21,
   23, 84, 23, 29, 78, 29, 28, 79, 28, 30, 77, 30, 30, 77, 29, 29]
def n54b1A1 : List ℕ :=
  [7764, 514, 432, 7761, 600, 351, 7753, 689, 273, 7740, 777, 203, 7719, 869, 134, 7695, 955, 84,
   7657, 1041, 44, 7610, 1125, 17, 7551, 1208, 5, 7480, 1288, 16, 7389, 1371, 5, 7317, 1452, 9,
   7232, 1534, 7, 7152, 1615, 10, 7068, 1697, 8, 6988, 1779, 6, 6908, 1861, 4, 6828, 1943, 2,
   6748, 2023, 9, 6661, 2103, 16, 6574, 2184, 18, 6491, 2265, 20, 6408, 2346, 22, 6325, 2428, 20,
   6245, 2510, 18, 6165, 2592, 16, 6085, 2675, 11, 6007, 2758, 6, 5929, 2838, 11, 5844, 2916, 21,
   5756, 2999, 16, 5678, 3078, 22, 5593, 3157, 28, 5508, 3237, 30, 5426, 3321, 23, 5349, 3400, 28,
   5265, 3480, 30, 5183, 3560, 32, 5101, 3640, 34, 5019, 3720, 36, 4937, 3800, 38, 4855, 3880, 40,
   4773, 3960, 42, 4691, 4042, 40, 4611, 4127, 32, 4534, 4212, 24, 4457, 4299, 13, 4381, 4381, 13,
   4299, 4457, 24, 4212, 4534, 32, 4127, 4611, 40, 4042, 4691, 42, 3960, 4773, 40, 3880, 4855, 38,
   3800, 4937, 36, 3720, 5019, 34, 3640, 5101, 32, 3560, 5183, 30, 3480, 5265, 28, 3400, 5349, 23,
   3321, 5426, 30, 3237, 5508, 28, 3157, 5593, 22, 3078, 5678, 16, 2999, 5756, 21, 2916, 5844, 11,
   2838, 5929, 6, 2758, 6007, 11, 2675, 6085, 16, 2592, 6165, 18, 2510, 6245, 20, 2428, 6325, 22,
   2346, 6408, 20, 2265, 6491, 18, 2184, 6574, 16, 2103, 6661, 9, 2023, 6748, 2, 1943, 6828, 4,
   1861, 6908, 6, 1779, 6988, 8, 1697, 7068, 10, 1615, 7152, 7, 1534, 7232, 9, 1452, 7317, 5,
   1371, 7389, 16, 1288, 7480, 5, 1208, 7551, 17, 1125, 7610, 44, 1041, 7657, 84, 955, 7695, 134,
   869, 7719, 203, 777, 7740, 273, 689, 7753, 351, 600, 7761, 432, 514]
def n54b1Q1 : List ℕ :=
  [100, 18, 15, 101, 20, 12, 101, 23, 10, 98, 28, 7, 99, 30, 6, 92, 42, 4, 90, 50, 3, 87, 60, 1,
   84, 72, 1, 81, 92, 1, 84, 73, 1, 82, 86, 1, 83, 81, 1, 82, 85, 1, 83, 81, 1, 83, 81, 1, 83, 81,
   1, 83, 81, 1, 81, 88, 1, 81, 88, 1, 82, 84, 1, 82, 84, 1, 82, 84, 1, 83, 81, 1, 83, 81, 1, 83,
   81, 1, 84, 79, 1, 84, 79, 1, 81, 86, 1, 79, 89, 1, 84, 79, 1, 80, 86, 1, 80, 86, 1, 81, 83, 1,
   85, 78, 1, 80, 85, 1, 81, 83, 1, 81, 83, 1, 81, 83, 1, 81, 83, 1, 81, 83, 1, 81, 83, 1, 81, 83,
   1, 83, 81, 1, 86, 78, 1, 86, 78, 1, 88, 77, 1, 83, 83, 1, 77, 88, 1, 78, 86, 1, 78, 86, 1, 81,
   83, 1, 83, 81, 1, 83, 81, 1, 83, 81, 1, 83, 81, 1, 83, 81, 1, 83, 81, 1, 83, 81, 1, 85, 80, 1,
   78, 85, 1, 83, 81, 1, 86, 80, 1, 86, 80, 1, 79, 84, 1, 89, 79, 1, 86, 81, 1, 79, 84, 1, 79, 84,
   1, 81, 83, 1, 81, 83, 1, 81, 83, 1, 84, 82, 1, 84, 82, 1, 84, 82, 1, 88, 81, 1, 88, 81, 1, 81,
   83, 1, 81, 83, 1, 81, 83, 1, 81, 83, 1, 85, 82, 1, 81, 83, 1, 86, 82, 1, 73, 84, 1, 92, 81, 1,
   72, 84, 1, 60, 87, 3, 50, 90, 4, 42, 92, 6, 30, 99, 7, 28, 98, 10, 23, 101, 12, 20, 101, 15,
   18]
theorem n54b1_1 : Row (2 * 54 - 1) 283 (1 * ((54 - 1) * (3 * 54 + 2))) n54b1G n54b1A1 n54b1Q1 := by
  decide +kernel
theorem n54b1_s1 : 2 * (∑ i ∈ range 283, per 283 n54b1A1 i) + 1 ≤ (2 * 54 ^ 2 - 1) * 283 * 1 := by
  decide +kernel

theorem case_n54b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 54 (t * ((54 - 1) * (3 * 54 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 54 283 1 1 (by norm_num) (by norm_num) (by norm_num) n54b1_1 n54b1_1
      (Nat.le_of_succ_le n54b1_s1) n54b1_s1 c

/-! ### r = 55, period 289 -/
def n55b1G : List ℕ :=
  [73, 36, 31, 78, 31, 29, 80, 29, 25, 84, 25, 26, 83, 26, 29, 80, 29, 20, 88, 21, 20, 89, 20, 8,
   95, 14, 13, 93, 16, 12, 92, 17, 11, 90, 19, 4, 91, 18, 8, 90, 19, 12, 89, 20, 16, 86, 23, 10,
   85, 24, 4, 86, 23, 7, 85, 24, 10, 84, 25, 13, 84, 25, 20, 83, 26, 27, 80, 29, 26, 78, 31, 21,
   80, 29, 27, 78, 31, 29, 77, 32, 31, 74, 35, 26, 75, 34, 28, 74, 35, 30, 74, 35, 35, 73, 36, 40,
   69, 40, 36, 68, 41, 32, 67, 42, 28, 67, 42, 27, 66, 43, 26, 65, 44, 25, 68, 41, 37, 66, 43, 45,
   60, 49, 37, 64, 45, 45, 61, 48, 46, 60, 49, 47, 59, 50, 48, 55, 54, 41, 52, 57, 27, 51, 58, 13,
   54, 54, 13, 58, 51, 27, 57, 52, 41, 54, 55, 48, 50, 59, 47, 49, 60, 46, 48, 61, 45, 45, 64, 37,
   49, 60, 45, 43, 66, 37, 41, 68, 25, 44, 65, 26, 43, 66, 27, 42, 67, 28, 42, 67, 32, 41, 68, 36,
   40, 69, 40, 36, 73, 35, 35, 74, 30, 35, 74, 28, 34, 75, 26, 35, 74, 31, 32, 77, 29, 31, 78, 27,
   29, 80, 21, 31, 78, 26, 29, 80, 27, 26, 83, 20, 25, 84, 13, 25, 84, 10, 24, 85, 7, 23, 86, 4,
   24, 85, 10, 23, 86, 16, 20, 89, 12, 19, 90, 8, 18, 91, 4, 19, 90, 11, 17, 92, 12, 16, 93, 13,
   14, 95, 8, 20, 89, 20, 21, 88, 20, 29, 80, 29, 26, 83, 26, 25, 84, 25, 29, 80, 29, 31, 78, 31,
   36]
def n55b1A1 : List ℕ :=
  [8073, 528, 432, 8072, 618, 348, 8064, 707, 272, 8050, 792, 208, 8026, 881, 145, 7997, 976, 79,
   7967, 1063, 39, 7918, 1150, 8, 7861, 1232, 13, 7774, 1315, 12, 7692, 1398, 11, 7610, 1482, 4,
   7533, 1564, 8, 7447, 1646, 12, 7361, 1728, 16, 7275, 1812, 10, 7197, 1896, 4, 7119, 1978, 7,
   7034, 2060, 10, 6949, 2142, 13, 6864, 2223, 20, 6776, 2304, 27, 6688, 2387, 26, 6606, 2471, 21,
   6527, 2552, 27, 6440, 2634, 29, 6356, 2716, 31, 6272, 2800, 26, 6193, 2882, 28, 6109, 2964, 30,
   6025, 3045, 35, 5939, 3126, 40, 5853, 3210, 36, 5773, 3294, 32, 5693, 3378, 28, 5613, 3461, 27,
   5531, 3544, 26, 5449, 3627, 25, 5367, 3705, 37, 5277, 3784, 45, 5190, 3870, 37, 5112, 3949, 45,
   5025, 4031, 46, 4942, 4113, 47, 4859, 4195, 48, 4776, 4281, 41, 4697, 4371, 27, 4621, 4461, 13,
   4545, 4545, 13, 4461, 4621, 27, 4371, 4697, 41, 4281, 4776, 48, 4195, 4859, 47, 4113, 4942, 46,
   4031, 5025, 45, 3949, 5112, 37, 3870, 5190, 45, 3784, 5277, 37, 3705, 5367, 25, 3627, 5449, 26,
   3544, 5531, 27, 3461, 5613, 28, 3378, 5693, 32, 3294, 5773, 36, 3210, 5853, 40, 3126, 5939, 35,
   3045, 6025, 30, 2964, 6109, 28, 2882, 6193, 26, 2800, 6272, 31, 2716, 6356, 29, 2634, 6440, 27,
   2552, 6527, 21, 2471, 6606, 26, 2387, 6688, 27, 2304, 6776, 20, 2223, 6864, 13, 2142, 6949, 10,
   2060, 7034, 7, 1978, 7119, 4, 1896, 7197, 10, 1812, 7275, 16, 1728, 7361, 12, 1646, 7447, 8,
   1564, 7533, 4, 1482, 7610, 11, 1398, 7692, 12, 1315, 7774, 13, 1232, 7861, 8, 1150, 7918, 39,
   1063, 7967, 79, 976, 7997, 145, 881, 8026, 208, 792, 8050, 272, 707, 8064, 348, 618, 8072, 432,
   528]
def n55b1Q1 : List ℕ :=
  [111, 15, 14, 104, 20, 12, 101, 25, 11, 96, 32, 8, 97, 34, 5, 100, 34, 4, 91, 51, 2, 89, 58, 1,
   83, 88, 1, 84, 83, 1, 84, 83, 1, 85, 78, 1, 83, 87, 1, 83, 87, 1, 83, 87, 1, 85, 79, 1, 85, 79,
   1, 83, 86, 1, 83, 86, 1, 83, 86, 1, 82, 89, 1, 82, 89, 1, 84, 83, 1, 85, 80, 1, 82, 88, 1, 83,
   85, 1, 83, 85, 1, 85, 80, 1, 83, 85, 1, 83, 85, 1, 82, 87, 1, 82, 87, 1, 85, 81, 1, 85, 81, 1,
   85, 81, 1, 84, 83, 1, 84, 83, 1, 84, 83, 1, 79, 91, 1, 80, 88, 1, 87, 79, 1, 80, 88, 1, 83, 84,
   1, 83, 84, 1, 83, 84, 1, 87, 80, 1, 91, 77, 1, 91, 77, 1, 85, 85, 1, 77, 91, 1, 77, 91, 1, 80,
   87, 1, 84, 83, 1, 84, 83, 1, 84, 83, 1, 88, 80, 1, 79, 87, 1, 88, 80, 1, 91, 79, 1, 83, 84, 1,
   83, 84, 1, 83, 84, 1, 81, 85, 1, 81, 85, 1, 81, 85, 1, 87, 82, 1, 87, 82, 1, 85, 83, 1, 85, 83,
   1, 80, 85, 1, 85, 83, 1, 85, 83, 1, 88, 82, 1, 80, 85, 1, 83, 84, 1, 89, 82, 1, 89, 82, 1, 86,
   83, 1, 86, 83, 1, 86, 83, 1, 79, 85, 1, 79, 85, 1, 87, 83, 1, 87, 83, 1, 87, 83, 1, 78, 85, 1,
   83, 84, 1, 83, 84, 1, 88, 83, 1, 58, 89, 2, 51, 91, 4, 34, 100, 5, 34, 97, 8, 32, 96, 11, 25,
   101, 12, 20, 104, 14, 15]
theorem n55b1_1 : Row (2 * 55 - 1) 289 (1 * ((55 - 1) * (3 * 55 + 2))) n55b1G n55b1A1 n55b1Q1 := by
  decide +kernel
theorem n55b1_s1 : 2 * (∑ i ∈ range 289, per 289 n55b1A1 i) + 1 ≤ (2 * 55 ^ 2 - 1) * 289 * 1 := by
  decide +kernel

theorem case_n55b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 55 (t * ((55 - 1) * (3 * 55 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 55 289 1 1 (by norm_num) (by norm_num) (by norm_num) n55b1_1 n55b1_1
      (Nat.le_of_succ_le n55b1_s1) n55b1_s1 c

/-! ### r = 56, period 295 -/
def n56b1G : List ℕ :=
  [80, 31, 29, 82, 29, 28, 83, 28, 26, 85, 26, 25, 86, 25, 26, 85, 26, 21, 88, 23, 19, 89, 22, 18,
   93, 18, 17, 94, 17, 10, 95, 16, 14, 91, 20, 3, 92, 19, 1, 93, 18, 10, 91, 20, 13, 89, 22, 11,
   88, 23, 9, 87, 24, 7, 86, 25, 5, 87, 24, 12, 84, 27, 10, 83, 28, 8, 83, 28, 10, 83, 28, 16, 82,
   29, 22, 79, 32, 20, 78, 33, 18, 77, 34, 16, 75, 36, 11, 77, 34, 16, 73, 38, 11, 77, 34, 24, 72,
   39, 22, 74, 37, 31, 71, 40, 33, 70, 41, 35, 69, 42, 37, 68, 43, 39, 67, 44, 41, 66, 45, 43, 62,
   49, 36, 64, 47, 38, 63, 48, 40, 62, 49, 42, 61, 50, 44, 59, 52, 42, 55, 56, 32, 55, 56, 24, 50,
   61, 4, 55, 55, 4, 61, 50, 24, 56, 55, 32, 56, 55, 42, 52, 59, 44, 50, 61, 42, 49, 62, 40, 48,
   63, 38, 47, 64, 36, 49, 62, 43, 45, 66, 41, 44, 67, 39, 43, 68, 37, 42, 69, 35, 41, 70, 33, 40,
   71, 31, 37, 74, 22, 39, 72, 24, 34, 77, 11, 38, 73, 16, 34, 77, 11, 36, 75, 16, 34, 77, 18, 33,
   78, 20, 32, 79, 22, 29, 82, 16, 28, 83, 10, 28, 83, 8, 28, 83, 10, 27, 84, 12, 24, 87, 5, 25,
   86, 7, 24, 87, 9, 23, 88, 11, 22, 89, 13, 20, 91, 10, 18, 93, 1, 19, 92, 3, 20, 91, 14, 16, 95,
   10, 17, 94, 17, 18, 93, 18, 22, 89, 19, 23, 88, 21, 26, 85, 26, 25, 86, 25, 26, 85, 26, 28, 83,
   28, 29, 82, 29, 31]
def n56b1A1 : List ℕ :=
  [8353, 551, 464, 8351, 637, 384, 8343, 724, 309, 8329, 810, 243, 8307, 897, 182, 8278, 988, 122,
   8246, 1076, 75, 8203, 1165, 35, 8152, 1251, 17, 8083, 1336, 10, 8005, 1420, 14, 7917, 1506, 3,
   7842, 1591, 1, 7759, 1674, 10, 7667, 1758, 13, 7580, 1843, 11, 7497, 1928, 9, 7414, 2013, 7,
   7331, 2098, 5, 7248, 2181, 12, 7158, 2266, 10, 7075, 2351, 8, 6992, 2435, 10, 6906, 2518, 16,
   6817, 2601, 22, 6728, 2686, 20, 6645, 2771, 18, 6562, 2856, 16, 6479, 2942, 11, 6398, 3025, 16,
   6310, 3111, 11, 6229, 3191, 24, 6136, 3276, 22, 6053, 3357, 31, 5963, 3440, 33, 5878, 3523, 35,
   5793, 3606, 37, 5708, 3689, 39, 5623, 3772, 41, 5538, 3855, 43, 5453, 3942, 36, 5373, 4025, 38,
   5288, 4108, 40, 5203, 4191, 42, 5118, 4274, 44, 5033, 4359, 42, 4950, 4448, 32, 4871, 4536, 24,
   4791, 4631, 4, 4716, 4716, 4, 4631, 4791, 24, 4536, 4871, 32, 4448, 4950, 42, 4359, 5033, 44,
   4274, 5118, 42, 4191, 5203, 40, 4108, 5288, 38, 4025, 5373, 36, 3942, 5453, 43, 3855, 5538, 41,
   3772, 5623, 39, 3689, 5708, 37, 3606, 5793, 35, 3523, 5878, 33, 3440, 5963, 31, 3357, 6053, 22,
   3276, 6136, 24, 3191, 6229, 11, 3111, 6310, 16, 3025, 6398, 11, 2942, 6479, 16, 2856, 6562, 18,
   2771, 6645, 20, 2686, 6728, 22, 2601, 6817, 16, 2518, 6906, 10, 2435, 6992, 8, 2351, 7075, 10,
   2266, 7158, 12, 2181, 7248, 5, 2098, 7331, 7, 2013, 7414, 9, 1928, 7497, 11, 1843, 7580, 13,
   1758, 7667, 10, 1674, 7759, 1, 1591, 7842, 3, 1506, 7917, 14, 1420, 8005, 10, 1336, 8083, 17,
   1251, 8152, 35, 1165, 8203, 75, 1076, 8246, 122, 988, 8278, 182, 897, 8307, 243, 810, 8329,
   309, 724, 8343, 384, 637, 8351, 464, 551]
def n56b1Q1 : List ℕ :=
  [105, 18, 16, 102, 22, 14, 101, 26, 12, 98, 32, 10, 97, 36, 7, 98, 38, 6, 94, 47, 4, 93, 53, 2,
   88, 70, 1, 86, 79, 1, 85, 89, 1, 87, 76, 1, 86, 84, 1, 84, 93, 1, 85, 88, 1, 86, 84, 1, 86, 84,
   1, 86, 84, 1, 86, 84, 1, 84, 91, 1, 86, 84, 1, 86, 84, 1, 85, 87, 1, 84, 90, 1, 84, 90, 1, 86,
   84, 1, 86, 84, 1, 86, 84, 1, 87, 82, 1, 84, 89, 1, 87, 82, 1, 81, 94, 1, 86, 84, 1, 82, 91, 1,
   84, 86, 1, 84, 86, 1, 84, 86, 1, 84, 86, 1, 84, 86, 1, 84, 86, 1, 88, 81, 1, 84, 86, 1, 84, 86,
   1, 84, 86, 1, 84, 86, 1, 86, 84, 1, 90, 80, 1, 89, 81, 1, 96, 76, 1, 86, 86, 1, 76, 96, 1, 81,
   89, 1, 80, 90, 1, 84, 86, 1, 86, 84, 1, 86, 84, 1, 86, 84, 1, 86, 84, 1, 81, 88, 1, 86, 84, 1,
   86, 84, 1, 86, 84, 1, 86, 84, 1, 86, 84, 1, 86, 84, 1, 91, 82, 1, 84, 86, 1, 94, 81, 1, 82, 87,
   1, 89, 84, 1, 82, 87, 1, 84, 86, 1, 84, 86, 1, 84, 86, 1, 90, 84, 1, 90, 84, 1, 87, 85, 1, 84,
   86, 1, 84, 86, 1, 91, 84, 1, 84, 86, 1, 84, 86, 1, 84, 86, 1, 84, 86, 1, 88, 85, 1, 93, 84, 1,
   84, 86, 1, 76, 87, 1, 89, 85, 1, 79, 86, 1, 70, 88, 2, 53, 93, 4, 47, 94, 6, 38, 98, 7, 36, 97,
   10, 32, 98, 12, 26, 101, 14, 22, 102, 16, 18]
theorem n56b1_1 : Row (2 * 56 - 1) 295 (1 * ((56 - 1) * (3 * 56 + 2))) n56b1G n56b1A1 n56b1Q1 := by
  decide +kernel
theorem n56b1_s1 : 2 * (∑ i ∈ range 295, per 295 n56b1A1 i) + 1 ≤ (2 * 56 ^ 2 - 1) * 295 * 1 := by
  decide +kernel

theorem case_n56b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 56 (t * ((56 - 1) * (3 * 56 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 56 295 1 1 (by norm_num) (by norm_num) (by norm_num) n56b1_1 n56b1_1
      (Nat.le_of_succ_le n56b1_s1) n56b1_s1 c

/-! ### r = 57, period 301 -/
def n57b1G : List ℕ :=
  [84, 29, 29, 84, 29, 28, 85, 28, 24, 89, 24, 25, 88, 25, 27, 85, 28, 24, 89, 24, 24, 89, 24, 16,
   91, 22, 14, 97, 16, 13, 96, 17, 12, 94, 19, 5, 94, 19, 4, 94, 19, 8, 93, 20, 12, 93, 20, 21,
   90, 23, 20, 88, 25, 14, 89, 24, 17, 88, 25, 20, 87, 26, 23, 87, 26, 30, 83, 30, 25, 82, 31, 20,
   81, 32, 15, 80, 33, 10, 82, 31, 16, 81, 32, 22, 76, 37, 14, 78, 35, 16, 77, 36, 18, 76, 37, 20,
   75, 38, 22, 75, 38, 27, 72, 41, 26, 70, 43, 22, 70, 43, 21, 69, 44, 20, 68, 45, 19, 71, 42, 31,
   66, 47, 30, 65, 48, 29, 67, 46, 37, 66, 47, 45, 63, 50, 46, 62, 51, 47, 60, 53, 46, 56, 57, 35,
   57, 56, 30, 53, 60, 16, 56, 56, 16, 60, 53, 30, 56, 57, 35, 57, 56, 46, 53, 60, 47, 51, 62, 46,
   50, 63, 45, 47, 66, 37, 46, 67, 29, 48, 65, 30, 47, 66, 31, 42, 71, 19, 45, 68, 20, 44, 69, 21,
   43, 70, 22, 43, 70, 26, 41, 72, 27, 38, 75, 22, 38, 75, 20, 37, 76, 18, 36, 77, 16, 35, 78, 14,
   37, 76, 22, 32, 81, 16, 31, 82, 10, 33, 80, 15, 32, 81, 20, 31, 82, 25, 30, 83, 30, 26, 87, 23,
   26, 87, 20, 25, 88, 17, 24, 89, 14, 25, 88, 20, 23, 90, 21, 20, 93, 12, 20, 93, 8, 19, 94, 4,
   19, 94, 5, 19, 94, 12, 17, 96, 13, 16, 97, 14, 22, 91, 16, 24, 89, 24, 24, 89, 24, 28, 85, 27,
   25, 88, 25, 24, 89, 24, 28, 85, 28, 29, 84, 29, 29]
def n57b1A1 : List ℕ :=
  [8651, 570, 487, 8648, 656, 407, 8640, 743, 332, 8627, 826, 270, 8603, 913, 209, 8574, 1006,
   144, 8544, 1096, 94, 8502, 1188, 48, 8455, 1278, 14, 8397, 1364, 13, 8312, 1450, 12, 8227,
   1537, 5, 8147, 1623, 4, 8062, 1708, 8, 7973, 1793, 12, 7884, 1877, 21, 7791, 1963, 20, 7706,
   2050, 14, 7625, 2135, 17, 7537, 2220, 20, 7449, 2305, 23, 7361, 2389, 30, 7270, 2476, 25, 7188,
   2563, 20, 7106, 2650, 15, 7024, 2737, 10, 6942, 2821, 16, 6852, 2905, 22, 6762, 2993, 14, 6682,
   3078, 16, 6595, 3163, 18, 6508, 3248, 20, 6421, 3333, 22, 6334, 3417, 27, 6245, 3503, 26, 6160,
   3590, 22, 6077, 3676, 21, 5992, 3762, 20, 5907, 3848, 19, 5822, 3929, 31, 5729, 4015, 30, 5644,
   4101, 29, 5559, 4183, 37, 5469, 4265, 45, 5379, 4350, 46, 5293, 4435, 47, 5207, 4521, 46, 5122,
   4612, 35, 5042, 4700, 30, 4959, 4793, 16, 4880, 4880, 16, 4793, 4959, 30, 4700, 5042, 35, 4612,
   5122, 46, 4521, 5207, 47, 4435, 5293, 46, 4350, 5379, 45, 4265, 5469, 37, 4183, 5559, 29, 4101,
   5644, 30, 4015, 5729, 31, 3929, 5822, 19, 3848, 5907, 20, 3762, 5992, 21, 3676, 6077, 22, 3590,
   6160, 26, 3503, 6245, 27, 3417, 6334, 22, 3333, 6421, 20, 3248, 6508, 18, 3163, 6595, 16, 3078,
   6682, 14, 2993, 6762, 22, 2905, 6852, 16, 2821, 6942, 10, 2737, 7024, 15, 2650, 7106, 20, 2563,
   7188, 25, 2476, 7270, 30, 2389, 7361, 23, 2305, 7449, 20, 2220, 7537, 17, 2135, 7625, 14, 2050,
   7706, 20, 1963, 7791, 21, 1877, 7884, 12, 1793, 7973, 8, 1708, 8062, 4, 1623, 8147, 5, 1537,
   8227, 12, 1450, 8312, 13, 1364, 8397, 14, 1278, 8455, 48, 1188, 8502, 94, 1096, 8544, 144,
   1006, 8574, 209, 913, 8603, 270, 826, 8627, 332, 743, 8640, 407, 656, 8648, 487, 570]
def n57b1Q1 : List ℕ :=
  [103, 20, 17, 103, 23, 15, 102, 27, 14, 97, 35, 11, 98, 37, 8, 101, 36, 6, 96, 46, 4, 96, 50, 3,
   93, 59, 1, 87, 86, 1, 87, 86, 1, 88, 81, 1, 87, 86, 1, 86, 90, 1, 86, 90, 1, 85, 94, 1, 87, 86,
   1, 88, 82, 1, 86, 89, 1, 86, 89, 1, 86, 89, 1, 85, 92, 1, 88, 83, 1, 88, 83, 1, 88, 83, 1, 88,
   83, 1, 85, 91, 1, 85, 91, 1, 89, 81, 1, 86, 88, 1, 86, 88, 1, 86, 88, 1, 86, 88, 1, 85, 90, 1,
   87, 86, 1, 88, 84, 1, 87, 86, 1, 87, 86, 1, 87, 86, 1, 82, 94, 1, 87, 86, 1, 87, 86, 1, 83, 91,
   1, 83, 91, 1, 86, 87, 1, 86, 87, 1, 87, 86, 1, 92, 81, 1, 89, 84, 1, 94, 80, 1, 88, 88, 1, 80,
   94, 1, 84, 89, 1, 81, 92, 1, 86, 87, 1, 87, 86, 1, 87, 86, 1, 91, 83, 1, 91, 83, 1, 86, 87, 1,
   86, 87, 1, 94, 82, 1, 86, 87, 1, 86, 87, 1, 86, 87, 1, 84, 88, 1, 86, 87, 1, 90, 85, 1, 88, 86,
   1, 88, 86, 1, 88, 86, 1, 88, 86, 1, 81, 89, 1, 91, 85, 1, 91, 85, 1, 83, 88, 1, 83, 88, 1, 83,
   88, 1, 83, 88, 1, 92, 85, 1, 89, 86, 1, 89, 86, 1, 89, 86, 1, 82, 88, 1, 86, 87, 1, 94, 85, 1,
   90, 86, 1, 90, 86, 1, 86, 87, 1, 81, 88, 1, 86, 87, 1, 86, 87, 1, 59, 93, 3, 50, 96, 4, 46, 96,
   6, 36, 101, 8, 37, 98, 11, 35, 97, 14, 27, 102, 15, 23, 103, 17, 20]
theorem n57b1_1 : Row (2 * 57 - 1) 301 (1 * ((57 - 1) * (3 * 57 + 2))) n57b1G n57b1A1 n57b1Q1 := by
  decide +kernel
theorem n57b1_s1 : 2 * (∑ i ∈ range 301, per 301 n57b1A1 i) + 1 ≤ (2 * 57 ^ 2 - 1) * 301 * 1 := by
  decide +kernel

theorem case_n57b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 57 (t * ((57 - 1) * (3 * 57 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 57 301 1 1 (by norm_num) (by norm_num) (by norm_num) n57b1_1 n57b1_1
      (Nat.le_of_succ_le n57b1_s1) n57b1_s1 c

/-! ### r = 58, period 307 -/
def n58b1G : List ℕ :=
  [88, 27, 26, 89, 26, 28, 87, 28, 23, 92, 23, 26, 89, 26, 24, 90, 25, 26, 89, 26, 21, 93, 22, 22,
   93, 22, 17, 94, 21, 11, 97, 18, 15, 95, 20, 3, 97, 18, 7, 95, 20, 5, 94, 21, 3, 94, 21, 6, 93,
   22, 9, 91, 24, 7, 90, 25, 5, 89, 26, 3, 90, 25, 10, 89, 26, 17, 87, 28, 19, 86, 29, 21, 86, 29,
   27, 83, 32, 25, 82, 33, 23, 81, 34, 21, 80, 35, 19, 79, 36, 17, 81, 34, 27, 75, 40, 19, 78, 37,
   25, 77, 38, 31, 72, 43, 23, 75, 40, 29, 71, 44, 24, 71, 44, 22, 72, 43, 27, 67, 48, 20, 70, 45,
   25, 67, 48, 23, 68, 47, 28, 65, 50, 26, 66, 49, 31, 64, 51, 33, 63, 52, 35, 62, 53, 37, 59, 56,
   33, 57, 58, 25, 52, 63, 5, 57, 57, 5, 63, 52, 25, 58, 57, 33, 56, 59, 37, 53, 62, 35, 52, 63,
   33, 51, 64, 31, 49, 66, 26, 50, 65, 28, 47, 68, 23, 48, 67, 25, 45, 70, 20, 48, 67, 27, 43, 72,
   22, 44, 71, 24, 44, 71, 29, 40, 75, 23, 43, 72, 31, 38, 77, 25, 37, 78, 19, 40, 75, 27, 34, 81,
   17, 36, 79, 19, 35, 80, 21, 34, 81, 23, 33, 82, 25, 32, 83, 27, 29, 86, 21, 29, 86, 19, 28, 87,
   17, 26, 89, 10, 25, 90, 3, 26, 89, 5, 25, 90, 7, 24, 91, 9, 22, 93, 6, 21, 94, 3, 21, 94, 5,
   20, 95, 7, 18, 97, 3, 20, 95, 15, 18, 97, 11, 21, 94, 17, 22, 93, 22, 22, 93, 21, 26, 89, 26,
   25, 90, 24, 26, 89, 26, 23, 92, 23, 28, 87, 28, 26, 89, 26, 27]
def n58b1A1 : List ℕ :=
  [8946, 594, 514, 8944, 675, 439, 8934, 762, 364, 8922, 843, 304, 8897, 931, 240, 8871, 1020,
   182, 8837, 1113, 125, 8800, 1202, 85, 8749, 1293, 49, 8693, 1383, 22, 8629, 1470, 15, 8548,
   1559, 3, 8471, 1646, 7, 8380, 1734, 5, 8294, 1822, 3, 8208, 1909, 6, 8118, 1996, 9, 8028, 2084,
   7, 7942, 2172, 5, 7856, 2260, 3, 7770, 2346, 10, 7677, 2432, 17, 7584, 2519, 19, 7495, 2606,
   21, 7406, 2692, 27, 7314, 2780, 25, 7228, 2868, 23, 7142, 2956, 21, 7056, 3044, 19, 6970, 3132,
   17, 6884, 3216, 27, 6790, 3306, 19, 6708, 3391, 25, 6617, 3476, 31, 6526, 3566, 23, 6444, 3651,
   29, 6353, 3740, 24, 6269, 3828, 22, 6183, 3913, 27, 6093, 4003, 20, 6010, 4088, 25, 5920, 4176,
   23, 5834, 4261, 28, 5744, 4349, 26, 5658, 4434, 31, 5568, 4520, 33, 5480, 4606, 35, 5392, 4692,
   37, 5304, 4781, 33, 5219, 4872, 25, 5136, 4970, 5, 5058, 5058, 5, 4970, 5136, 25, 4872, 5219,
   33, 4781, 5304, 37, 4692, 5392, 35, 4606, 5480, 33, 4520, 5568, 31, 4434, 5658, 26, 4349, 5744,
   28, 4261, 5834, 23, 4176, 5920, 25, 4088, 6010, 20, 4003, 6093, 27, 3913, 6183, 22, 3828, 6269,
   24, 3740, 6353, 29, 3651, 6444, 23, 3566, 6526, 31, 3476, 6617, 25, 3391, 6708, 19, 3306, 6790,
   27, 3216, 6884, 17, 3132, 6970, 19, 3044, 7056, 21, 2956, 7142, 23, 2868, 7228, 25, 2780, 7314,
   27, 2692, 7406, 21, 2606, 7495, 19, 2519, 7584, 17, 2432, 7677, 10, 2346, 7770, 3, 2260, 7856,
   5, 2172, 7942, 7, 2084, 8028, 9, 1996, 8118, 6, 1909, 8208, 3, 1822, 8294, 5, 1734, 8380, 7,
   1646, 8471, 3, 1559, 8548, 15, 1470, 8629, 22, 1383, 8693, 49, 1293, 8749, 85, 1202, 8800, 125,
   1113, 8837, 182, 1020, 8871, 240, 931, 8897, 304, 843, 8922, 364, 762, 8934, 439, 675, 8944,
   514, 594]
def n58b1Q1 : List ℕ :=
  [102, 22, 20, 101, 26, 16, 103, 28, 16, 97, 37, 12, 100, 36, 10, 99, 41, 7, 100, 43, 6, 95, 55,
   4, 95, 59, 3, 93, 66, 2, 89, 82, 1, 90, 78, 1, 88, 92, 1, 89, 87, 1, 89, 87, 1, 88, 91, 1, 88,
   91, 1, 89, 87, 1, 89, 87, 1, 89, 87, 1, 87, 94, 1, 87, 94, 1, 88, 90, 1, 88, 90, 1, 87, 93, 1,
   89, 87, 1, 89, 87, 1, 89, 87, 1, 89, 87, 1, 89, 87, 1, 85, 95, 1, 91, 83, 1, 86, 92, 1, 86, 92,
   1, 91, 83, 1, 86, 92, 1, 90, 85, 1, 89, 87, 1, 86, 91, 1, 91, 84, 1, 86, 91, 1, 89, 87, 1, 86,
   91, 1, 89, 87, 1, 86, 91, 1, 87, 89, 1, 87, 89, 1, 87, 89, 1, 90, 86, 1, 92, 84, 1, 99, 79, 1,
   89, 89, 1, 79, 99, 1, 84, 92, 1, 86, 90, 1, 89, 87, 1, 89, 87, 1, 89, 87, 1, 91, 86, 1, 87, 89,
   1, 91, 86, 1, 87, 89, 1, 91, 86, 1, 84, 91, 1, 91, 86, 1, 87, 89, 1, 85, 90, 1, 92, 86, 1, 83,
   91, 1, 92, 86, 1, 92, 86, 1, 83, 91, 1, 95, 85, 1, 87, 89, 1, 87, 89, 1, 87, 89, 1, 87, 89, 1,
   87, 89, 1, 93, 87, 1, 90, 88, 1, 90, 88, 1, 94, 87, 1, 94, 87, 1, 87, 89, 1, 87, 89, 1, 87, 89,
   1, 91, 88, 1, 91, 88, 1, 87, 89, 1, 87, 89, 1, 92, 88, 1, 78, 90, 1, 82, 89, 2, 66, 93, 3, 59,
   95, 4, 55, 95, 6, 43, 100, 7, 41, 99, 10, 36, 100, 12, 37, 97, 16, 28, 103, 16, 26, 101, 20,
   22]
theorem n58b1_1 : Row (2 * 58 - 1) 307 (1 * ((58 - 1) * (3 * 58 + 2))) n58b1G n58b1A1 n58b1Q1 := by
  decide +kernel
theorem n58b1_s1 : 2 * (∑ i ∈ range 307, per 307 n58b1A1 i) + 1 ≤ (2 * 58 ^ 2 - 1) * 307 * 1 := by
  decide +kernel

theorem case_n58b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 58 (t * ((58 - 1) * (3 * 58 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 58 307 1 1 (by norm_num) (by norm_num) (by norm_num) n58b1_1 n58b1_1
      (Nat.le_of_succ_le n58b1_s1) n58b1_s1 c

/-! ### r = 59, period 313 -/
def n59b1G : List ℕ :=
  [89, 28, 30, 87, 30, 28, 88, 29, 25, 92, 25, 25, 92, 25, 27, 90, 27, 25, 92, 25, 24, 93, 24, 16,
   96, 21, 15, 101, 16, 14, 100, 17, 13, 99, 18, 12, 97, 20, 5, 98, 19, 9, 97, 20, 13, 96, 21, 17,
   93, 24, 11, 92, 25, 5, 92, 25, 4, 92, 25, 7, 91, 26, 10, 90, 27, 13, 90, 27, 20, 89, 28, 27,
   86, 31, 26, 84, 33, 21, 83, 34, 16, 85, 32, 22, 83, 34, 24, 82, 35, 26, 81, 36, 28, 80, 37, 30,
   79, 38, 32, 79, 38, 37, 78, 39, 42, 75, 42, 41, 75, 42, 43, 73, 44, 42, 71, 46, 38, 70, 47, 34,
   74, 43, 46, 68, 49, 42, 68, 49, 41, 70, 47, 49, 63, 54, 39, 65, 52, 38, 64, 53, 37, 63, 54, 36,
   62, 55, 35, 61, 56, 34, 59, 58, 29, 55, 62, 15, 58, 58, 15, 62, 55, 29, 58, 59, 34, 56, 61, 35,
   55, 62, 36, 54, 63, 37, 53, 64, 38, 52, 65, 39, 54, 63, 49, 47, 70, 41, 49, 68, 42, 49, 68, 46,
   43, 74, 34, 47, 70, 38, 46, 71, 42, 44, 73, 43, 42, 75, 41, 42, 75, 42, 39, 78, 37, 38, 79, 32,
   38, 79, 30, 37, 80, 28, 36, 81, 26, 35, 82, 24, 34, 83, 22, 32, 85, 16, 34, 83, 21, 33, 84, 26,
   31, 86, 27, 28, 89, 20, 27, 90, 13, 27, 90, 10, 26, 91, 7, 25, 92, 4, 25, 92, 5, 25, 92, 11,
   24, 93, 17, 21, 96, 13, 20, 97, 9, 19, 98, 5, 20, 97, 12, 18, 99, 13, 17, 100, 14, 16, 101, 15,
   21, 96, 16, 24, 93, 24, 25, 92, 25, 27, 90, 27, 25, 92, 25, 25, 92, 25, 29, 88, 28, 30, 87, 30,
   28]
def n59b1A1 : List ℕ :=
  [9311, 588, 504, 9307, 678, 420, 9299, 769, 341, 9286, 856, 275, 9262, 946, 212, 9232, 1041,
   148, 9199, 1135, 94, 9157, 1230, 47, 9108, 1322, 15, 9046, 1411, 14, 8958, 1500, 13, 8870,
   1589, 12, 8782, 1679, 5, 8699, 1767, 9, 8607, 1855, 13, 8515, 1943, 17, 8423, 2033, 11, 8339,
   2123, 5, 8255, 2212, 4, 8167, 2300, 7, 8076, 2388, 10, 7985, 2476, 13, 7894, 2563, 20, 7800,
   2650, 27, 7706, 2739, 26, 7618, 2829, 21, 7533, 2919, 16, 7448, 3006, 22, 7355, 3094, 24, 7265,
   3182, 26, 7175, 3270, 28, 7085, 3358, 30, 6995, 3446, 32, 6905, 3533, 37, 6813, 3620, 42, 6721,
   3709, 41, 6633, 3797, 43, 6543, 3886, 42, 6455, 3976, 38, 6369, 4066, 34, 6283, 4150, 46, 6187,
   4240, 42, 6101, 4329, 41, 6013, 4414, 49, 5920, 4507, 39, 5837, 4596, 38, 5749, 4685, 37, 5661,
   4774, 36, 5573, 4863, 35, 5485, 4952, 34, 5397, 5043, 29, 5311, 5139, 15, 5229, 5229, 15, 5139,
   5311, 29, 5043, 5397, 34, 4952, 5485, 35, 4863, 5573, 36, 4774, 5661, 37, 4685, 5749, 38, 4596,
   5837, 39, 4507, 5920, 49, 4414, 6013, 41, 4329, 6101, 42, 4240, 6187, 46, 4150, 6283, 34, 4066,
   6369, 38, 3976, 6455, 42, 3886, 6543, 43, 3797, 6633, 41, 3709, 6721, 42, 3620, 6813, 37, 3533,
   6905, 32, 3446, 6995, 30, 3358, 7085, 28, 3270, 7175, 26, 3182, 7265, 24, 3094, 7355, 22, 3006,
   7448, 16, 2919, 7533, 21, 2829, 7618, 26, 2739, 7706, 27, 2650, 7800, 20, 2563, 7894, 13, 2476,
   7985, 10, 2388, 8076, 7, 2300, 8167, 4, 2212, 8255, 5, 2123, 8339, 11, 2033, 8423, 17, 1943,
   8515, 13, 1855, 8607, 9, 1767, 8699, 5, 1679, 8782, 12, 1589, 8870, 13, 1500, 8958, 14, 1411,
   9046, 15, 1322, 9108, 47, 1230, 9157, 94, 1135, 9199, 148, 1041, 9232, 212, 946, 9262, 275,
   856, 9286, 341, 769, 9299, 420, 678, 9307, 504, 588]
def n59b1Q1 : List ℕ :=
  [105, 21, 17, 107, 23, 15, 106, 27, 14, 101, 35, 11, 101, 38, 8, 103, 39, 6, 100, 46, 4, 99, 52,
   3, 95, 63, 1, 90, 89, 1, 90, 89, 1, 90, 89, 1, 91, 84, 1, 89, 93, 1, 89, 93, 1, 89, 93, 1, 91,
   85, 1, 91, 85, 1, 90, 89, 1, 89, 92, 1, 89, 92, 1, 89, 92, 1, 88, 95, 1, 88, 95, 1, 90, 89, 1,
   91, 86, 1, 91, 86, 1, 88, 94, 1, 89, 91, 1, 89, 91, 1, 89, 91, 1, 89, 91, 1, 89, 91, 1, 88, 93,
   1, 88, 93, 1, 90, 89, 1, 89, 91, 1, 90, 89, 1, 91, 87, 1, 91, 87, 1, 85, 97, 1, 91, 87, 1, 90,
   89, 1, 86, 94, 1, 94, 84, 1, 90, 89, 1, 90, 89, 1, 90, 89, 1, 90, 89, 1, 90, 89, 1, 92, 87, 1,
   97, 83, 1, 91, 91, 1, 83, 97, 1, 87, 92, 1, 89, 90, 1, 89, 90, 1, 89, 90, 1, 89, 90, 1, 89, 90,
   1, 84, 94, 1, 94, 86, 1, 89, 90, 1, 87, 91, 1, 97, 85, 1, 87, 91, 1, 87, 91, 1, 89, 90, 1, 91,
   89, 1, 89, 90, 1, 93, 88, 1, 93, 88, 1, 91, 89, 1, 91, 89, 1, 91, 89, 1, 91, 89, 1, 91, 89, 1,
   94, 88, 1, 86, 91, 1, 86, 91, 1, 89, 90, 1, 95, 88, 1, 95, 88, 1, 92, 89, 1, 92, 89, 1, 92, 89,
   1, 89, 90, 1, 85, 91, 1, 85, 91, 1, 93, 89, 1, 93, 89, 1, 93, 89, 1, 84, 91, 1, 89, 90, 1, 89,
   90, 1, 89, 90, 1, 63, 95, 3, 52, 99, 4, 46, 100, 6, 39, 103, 8, 38, 101, 11, 35, 101, 14, 27,
   106, 15, 23, 107, 17, 21]
theorem n59b1_1 : Row (2 * 59 - 1) 313 (1 * ((59 - 1) * (3 * 59 + 2))) n59b1G n59b1A1 n59b1Q1 := by
  decide +kernel
theorem n59b1_s1 : 2 * (∑ i ∈ range 313, per 313 n59b1A1 i) + 1 ≤ (2 * 59 ^ 2 - 1) * 313 * 1 := by
  decide +kernel

theorem case_n59b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 59 (t * ((59 - 1) * (3 * 59 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 59 313 1 1 (by norm_num) (by norm_num) (by norm_num) n59b1_1 n59b1_1
      (Nat.le_of_succ_le n59b1_s1) n59b1_s1 c

/-! ### r = 60, period 319 -/
def n60b1G : List ℕ :=
  [91, 28, 28, 91, 28, 28, 91, 28, 23, 96, 23, 26, 93, 26, 27, 92, 27, 22, 96, 23, 26, 93, 26, 18,
   97, 22, 18, 101, 18, 11, 101, 18, 15, 99, 20, 3, 101, 18, 7, 99, 20, 5, 98, 21, 3, 97, 22, 1,
   97, 22, 4, 97, 22, 12, 94, 25, 10, 93, 26, 8, 92, 27, 6, 91, 28, 4, 90, 29, 2, 92, 27, 13, 89,
   30, 15, 89, 30, 21, 87, 32, 23, 85, 34, 21, 84, 35, 19, 83, 36, 17, 83, 36, 19, 80, 39, 14, 79,
   40, 9, 78, 41, 4, 82, 37, 17, 80, 39, 26, 78, 41, 32, 76, 43, 34, 73, 46, 29, 71, 48, 22, 74,
   45, 27, 73, 46, 32, 71, 48, 34, 70, 49, 36, 69, 50, 38, 68, 51, 40, 67, 52, 42, 65, 54, 40, 64,
   55, 38, 62, 57, 34, 62, 57, 32, 56, 63, 15, 57, 62, 4, 59, 59, 4, 62, 57, 15, 63, 56, 32, 57,
   62, 34, 57, 62, 38, 55, 64, 40, 54, 65, 42, 52, 67, 40, 51, 68, 38, 50, 69, 36, 49, 70, 34, 48,
   71, 32, 46, 73, 27, 45, 74, 22, 48, 71, 29, 46, 73, 34, 43, 76, 32, 41, 78, 26, 39, 80, 17, 37,
   82, 4, 41, 78, 9, 40, 79, 14, 39, 80, 19, 36, 83, 17, 36, 83, 19, 35, 84, 21, 34, 85, 23, 32,
   87, 21, 30, 89, 15, 30, 89, 13, 27, 92, 2, 29, 90, 4, 28, 91, 6, 27, 92, 8, 26, 93, 10, 25, 94,
   12, 22, 97, 4, 22, 97, 1, 22, 97, 3, 21, 98, 5, 20, 99, 7, 18, 101, 3, 20, 99, 15, 18, 101, 11,
   18, 101, 18, 22, 97, 18, 26, 93, 26, 23, 96, 22, 27, 92, 27, 26, 93, 26, 23, 96, 23, 28, 91,
   28, 28, 91, 28, 28]
def n60b1A1 : List ℕ :=
  [9624, 610, 526, 9621, 697, 445, 9612, 787, 368, 9599, 871, 306, 9573, 962, 240, 9545, 1057,
   176, 9513, 1149, 126, 9468, 1246, 72, 9424, 1340, 35, 9365, 1431, 22, 9287, 1521, 15, 9203,
   1613, 3, 9123, 1703, 7, 9029, 1794, 5, 8940, 1885, 3, 8851, 1976, 1, 8762, 2066, 4, 8669, 2155,
   12, 8572, 2246, 10, 8483, 2337, 8, 8394, 2428, 6, 8305, 2519, 4, 8216, 2610, 2, 8127, 2698, 13,
   8028, 2788, 15, 7936, 2877, 21, 7841, 2967, 23, 7749, 3058, 21, 7660, 3149, 19, 7571, 3240, 17,
   7482, 3330, 19, 7390, 3422, 14, 7303, 3514, 9, 7216, 3606, 4, 7129, 3692, 17, 7030, 3779, 26,
   6934, 3867, 32, 6840, 3956, 34, 6749, 4048, 29, 6662, 4141, 22, 6576, 4229, 27, 6483, 4317, 32,
   6390, 4406, 34, 6299, 4495, 36, 6208, 4584, 38, 6117, 4673, 40, 6026, 4762, 42, 5935, 4853, 40,
   5846, 4944, 38, 5757, 5036, 34, 5669, 5127, 32, 5580, 5226, 15, 5498, 5322, 4, 5413, 5413, 4,
   5322, 5498, 15, 5226, 5580, 32, 5127, 5669, 34, 5036, 5757, 38, 4944, 5846, 40, 4853, 5935, 42,
   4762, 6026, 40, 4673, 6117, 38, 4584, 6208, 36, 4495, 6299, 34, 4406, 6390, 32, 4317, 6483, 27,
   4229, 6576, 22, 4141, 6662, 29, 4048, 6749, 34, 3956, 6840, 32, 3867, 6934, 26, 3779, 7030, 17,
   3692, 7129, 4, 3606, 7216, 9, 3514, 7303, 14, 3422, 7390, 19, 3330, 7482, 17, 3240, 7571, 19,
   3149, 7660, 21, 3058, 7749, 23, 2967, 7841, 21, 2877, 7936, 15, 2788, 8028, 13, 2698, 8127, 2,
   2610, 8216, 4, 2519, 8305, 6, 2428, 8394, 8, 2337, 8483, 10, 2246, 8572, 12, 2155, 8669, 4,
   2066, 8762, 1, 1976, 8851, 3, 1885, 8940, 5, 1794, 9029, 7, 1703, 9123, 3, 1613, 9203, 15,
   1521, 9287, 22, 1431, 9365, 35, 1340, 9424, 72, 1246, 9468, 126, 1149, 9513, 176, 1057, 9545,
   240, 962, 9573, 306, 871, 9599, 368, 787, 9612, 445, 697, 9621, 526, 610]
def n60b1Q1 : List ℕ :=
  [106, 22, 19, 106, 25, 16, 106, 29, 16, 100, 38, 12, 103, 37, 9, 104, 40, 8, 100, 50, 5, 102,
   48, 4, 98, 61, 2, 93, 80, 2, 92, 85, 1, 93, 81, 1, 91, 95, 1, 92, 90, 1, 92, 90, 1, 92, 90, 1,
   91, 94, 1, 90, 98, 1, 92, 90, 1, 92, 90, 1, 92, 90, 1, 92, 90, 1, 92, 90, 1, 89, 100, 1, 91,
   93, 1, 90, 96, 1, 91, 93, 1, 92, 90, 1, 92, 90, 1, 92, 90, 1, 91, 93, 1, 93, 88, 1, 93, 88, 1,
   93, 88, 1, 87, 100, 1, 88, 97, 1, 89, 95, 1, 90, 92, 1, 93, 88, 1, 94, 87, 1, 89, 94, 1, 89,
   94, 1, 90, 92, 1, 90, 92, 1, 90, 92, 1, 90, 92, 1, 90, 92, 1, 92, 90, 1, 92, 90, 1, 93, 89, 1,
   92, 90, 1, 100, 83, 1, 97, 86, 1, 92, 92, 1, 86, 97, 1, 83, 100, 1, 90, 92, 1, 89, 93, 1, 90,
   92, 1, 90, 92, 1, 92, 90, 1, 92, 90, 1, 92, 90, 1, 92, 90, 1, 92, 90, 1, 94, 89, 1, 94, 89, 1,
   87, 94, 1, 88, 93, 1, 92, 90, 1, 95, 89, 1, 97, 88, 1, 100, 87, 1, 88, 93, 1, 88, 93, 1, 88,
   93, 1, 93, 91, 1, 90, 92, 1, 90, 92, 1, 90, 92, 1, 93, 91, 1, 96, 90, 1, 93, 91, 1, 100, 89, 1,
   90, 92, 1, 90, 92, 1, 90, 92, 1, 90, 92, 1, 90, 92, 1, 98, 90, 1, 94, 91, 1, 90, 92, 1, 90, 92,
   1, 90, 92, 1, 95, 91, 1, 81, 93, 1, 85, 92, 2, 80, 93, 2, 61, 98, 4, 48, 102, 5, 50, 100, 8,
   40, 104, 9, 37, 103, 12, 38, 100, 16, 29, 106, 16, 25, 106, 19, 22]
theorem n60b1_1 : Row (2 * 60 - 1) 319 (1 * ((60 - 1) * (3 * 60 + 2))) n60b1G n60b1A1 n60b1Q1 := by
  decide +kernel
theorem n60b1_s1 : 2 * (∑ i ∈ range 319, per 319 n60b1A1 i) + 1 ≤ (2 * 60 ^ 2 - 1) * 319 * 1 := by
  decide +kernel

theorem case_n60b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 60 (t * ((60 - 1) * (3 * 60 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 60 319 1 1 (by norm_num) (by norm_num) (by norm_num) n60b1_1 n60b1_1
      (Nat.le_of_succ_le n60b1_s1) n60b1_s1 c

/-! ### r = 61, period 319 -/
def n61b1G : List ℕ :=
  [86, 35, 33, 87, 34, 36, 85, 36, 34, 87, 34, 35, 86, 35, 33, 88, 33, 30, 91, 30, 19, 98, 23, 15,
   104, 17, 7, 105, 16, 12, 104, 17, 17, 101, 20, 10, 100, 21, 3, 101, 20, 7, 100, 21, 11, 99, 22,
   15, 96, 25, 9, 95, 26, 3, 97, 24, 11, 95, 26, 14, 94, 27, 17, 93, 28, 20, 93, 28, 27, 92, 29,
   34, 87, 34, 25, 87, 34, 20, 86, 35, 15, 88, 33, 21, 86, 35, 23, 85, 36, 25, 84, 37, 27, 83, 38,
   29, 82, 39, 31, 82, 39, 36, 81, 40, 41, 79, 42, 43, 78, 43, 45, 76, 45, 44, 76, 45, 46, 75, 46,
   48, 72, 49, 44, 71, 50, 40, 71, 50, 39, 73, 48, 47, 72, 49, 55, 66, 55, 47, 67, 54, 46, 67, 54,
   47, 66, 55, 48, 65, 56, 49, 62, 59, 44, 58, 63, 30, 57, 64, 16, 60, 60, 16, 64, 57, 30, 63, 58,
   44, 59, 62, 49, 56, 65, 48, 55, 66, 47, 54, 67, 46, 54, 67, 47, 55, 66, 55, 49, 72, 47, 48, 73,
   39, 50, 71, 40, 50, 71, 44, 49, 72, 48, 46, 75, 46, 45, 76, 44, 45, 76, 45, 43, 78, 43, 42, 79,
   41, 40, 81, 36, 39, 82, 31, 39, 82, 29, 38, 83, 27, 37, 84, 25, 36, 85, 23, 35, 86, 21, 33, 88,
   15, 35, 86, 20, 34, 87, 25, 34, 87, 34, 29, 92, 27, 28, 93, 20, 28, 93, 17, 27, 94, 14, 26, 95,
   11, 24, 97, 3, 26, 95, 9, 25, 96, 15, 22, 99, 11, 21, 100, 7, 20, 101, 3, 21, 100, 10, 20, 101,
   17, 17, 104, 12, 16, 105, 7, 17, 104, 15, 23, 98, 19, 30, 91, 30, 33, 88, 33, 35, 86, 35, 34,
   87, 34, 36, 85, 36, 34, 87, 33, 35]
def n61b1A1 : List ℕ :=
  [9920, 648, 551, 9918, 745, 459, 9909, 849, 366, 9896, 952, 280, 9876, 1059, 196, 9851, 1165,
   120, 9819, 1269, 55, 9779, 1366, 15, 9720, 1459, 7, 9635, 1550, 12, 9539, 1641, 17, 9443, 1734,
   10, 9357, 1827, 3, 9271, 1918, 7, 9176, 2009, 11, 9081, 2100, 15, 8986, 2193, 9, 8899, 2286, 3,
   8812, 2376, 11, 8714, 2467, 14, 8620, 2558, 17, 8526, 2649, 20, 8432, 2739, 27, 8335, 2829, 34,
   8238, 2923, 25, 8153, 3016, 20, 8065, 3109, 15, 7977, 3199, 21, 7881, 3290, 23, 7788, 3381, 25,
   7695, 3472, 27, 7602, 3563, 29, 7509, 3654, 31, 7416, 3744, 36, 7321, 3834, 41, 7226, 3925, 43,
   7133, 4016, 45, 7040, 4108, 44, 6949, 4199, 46, 6856, 4290, 48, 6763, 4383, 44, 6674, 4476, 40,
   6585, 4568, 39, 6494, 4656, 47, 6398, 4744, 55, 6302, 4839, 47, 6215, 4931, 46, 6124, 5022, 47,
   6032, 5113, 48, 5940, 5204, 49, 5848, 5298, 44, 5759, 5397, 30, 5674, 5496, 16, 5589, 5589, 16,
   5496, 5674, 30, 5397, 5759, 44, 5298, 5848, 49, 5204, 5940, 48, 5113, 6032, 47, 5022, 6124, 46,
   4931, 6215, 47, 4839, 6302, 55, 4744, 6398, 47, 4656, 6494, 39, 4568, 6585, 40, 4476, 6674, 44,
   4383, 6763, 48, 4290, 6856, 46, 4199, 6949, 44, 4108, 7040, 45, 4016, 7133, 43, 3925, 7226, 41,
   3834, 7321, 36, 3744, 7416, 31, 3654, 7509, 29, 3563, 7602, 27, 3472, 7695, 25, 3381, 7788, 23,
   3290, 7881, 21, 3199, 7977, 15, 3109, 8065, 20, 3016, 8153, 25, 2923, 8238, 34, 2829, 8335, 27,
   2739, 8432, 20, 2649, 8526, 17, 2558, 8620, 14, 2467, 8714, 11, 2376, 8812, 3, 2286, 8899, 9,
   2193, 8986, 15, 2100, 9081, 11, 2009, 9176, 7, 1918, 9271, 3, 1827, 9357, 10, 1734, 9443, 17,
   1641, 9539, 12, 1550, 9635, 7, 1459, 9720, 15, 1366, 9779, 55, 1269, 9819, 120, 1165, 9851,
   196, 1059, 9876, 280, 952, 9896, 366, 849, 9909, 459, 745, 9918, 551, 648]
def n61b1Q1 : List ℕ :=
  [116, 19, 17, 114, 22, 13, 117, 24, 11, 114, 28, 8, 115, 31, 6, 112, 36, 4, 108, 43, 3, 100, 60,
   1, 94, 86, 1, 92, 97, 1, 92, 97, 1, 94, 87, 1, 94, 87, 1, 92, 96, 1, 92, 96, 1, 92, 96, 1, 94,
   88, 1, 94, 88, 1, 91, 99, 1, 92, 95, 1, 92, 95, 1, 92, 95, 1, 91, 98, 1, 91, 98, 1, 95, 86, 1,
   94, 89, 1, 94, 89, 1, 91, 97, 1, 92, 94, 1, 92, 94, 1, 92, 94, 1, 92, 94, 1, 92, 94, 1, 91, 96,
   1, 91, 96, 1, 92, 94, 1, 92, 94, 1, 93, 92, 1, 92, 94, 1, 92, 94, 1, 94, 90, 1, 94, 90, 1, 93,
   92, 1, 89, 97, 1, 89, 97, 1, 96, 88, 1, 93, 92, 1, 92, 93, 1, 92, 93, 1, 92, 93, 1, 95, 90, 1,
   100, 86, 1, 100, 86, 1, 94, 94, 1, 86, 100, 1, 86, 100, 1, 90, 95, 1, 93, 92, 1, 93, 92, 1, 93,
   92, 1, 92, 93, 1, 88, 96, 1, 97, 89, 1, 97, 89, 1, 92, 93, 1, 90, 94, 1, 90, 94, 1, 94, 92, 1,
   94, 92, 1, 92, 93, 1, 94, 92, 1, 94, 92, 1, 96, 91, 1, 96, 91, 1, 94, 92, 1, 94, 92, 1, 94, 92,
   1, 94, 92, 1, 94, 92, 1, 97, 91, 1, 89, 94, 1, 89, 94, 1, 86, 95, 1, 98, 91, 1, 98, 91, 1, 95,
   92, 1, 95, 92, 1, 95, 92, 1, 99, 91, 1, 88, 94, 1, 88, 94, 1, 96, 92, 1, 96, 92, 1, 96, 92, 1,
   87, 94, 1, 87, 94, 1, 97, 92, 1, 97, 92, 1, 86, 94, 1, 60, 100, 3, 43, 108, 4, 36, 112, 6, 31,
   115, 8, 28, 114, 11, 24, 117, 13, 22, 114, 17, 19]
theorem n61b1_1 : Row (2 * 61 - 1) 319 (1 * ((61 - 1) * (3 * 61 + 2))) n61b1G n61b1A1 n61b1Q1 := by
  decide +kernel
theorem n61b1_s1 : 2 * (∑ i ∈ range 319, per 319 n61b1A1 i) + 1 ≤ (2 * 61 ^ 2 - 1) * 319 * 1 := by
  decide +kernel

theorem case_n61b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 61 (t * ((61 - 1) * (3 * 61 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 61 319 1 1 (by norm_num) (by norm_num) (by norm_num) n61b1_1 n61b1_1
      (Nat.le_of_succ_le n61b1_s1) n61b1_s1 c

/-! ### r = 62, period 331 -/
def n62b1G : List ℕ :=
  [97, 26, 25, 98, 25, 25, 98, 25, 24, 99, 24, 25, 98, 25, 25, 98, 25, 24, 99, 24, 23, 100, 23,
   23, 98, 25, 23, 98, 25, 23, 100, 23, 15, 103, 20, 3, 105, 18, 7, 103, 20, 5, 102, 21, 3, 101,
   22, 1, 101, 22, 4, 100, 23, 7, 99, 24, 10, 97, 26, 8, 96, 27, 6, 97, 26, 13, 96, 27, 20, 93,
   30, 18, 93, 30, 20, 92, 31, 22, 91, 32, 24, 89, 34, 22, 88, 35, 20, 87, 36, 18, 87, 36, 20, 85,
   38, 18, 86, 37, 23, 85, 38, 29, 81, 42, 24, 83, 40, 30, 77, 46, 19, 81, 42, 25, 77, 46, 20, 79,
   44, 26, 76, 47, 24, 77, 46, 29, 72, 51, 22, 75, 48, 27, 74, 49, 32, 71, 52, 30, 70, 53, 28, 71,
   52, 33, 69, 54, 35, 68, 55, 37, 67, 56, 39, 65, 58, 37, 64, 59, 35, 61, 62, 27, 56, 67, 7, 61,
   61, 7, 67, 56, 27, 62, 61, 35, 59, 64, 37, 58, 65, 39, 56, 67, 37, 55, 68, 35, 54, 69, 33, 52,
   71, 28, 53, 70, 30, 52, 71, 32, 49, 74, 27, 48, 75, 22, 51, 72, 29, 46, 77, 24, 47, 76, 26, 44,
   79, 20, 46, 77, 25, 42, 81, 19, 46, 77, 30, 40, 83, 24, 42, 81, 29, 38, 85, 23, 37, 86, 18, 38,
   85, 20, 36, 87, 18, 36, 87, 20, 35, 88, 22, 34, 89, 24, 32, 91, 22, 31, 92, 20, 30, 93, 18, 30,
   93, 20, 27, 96, 13, 26, 97, 6, 27, 96, 8, 26, 97, 10, 24, 99, 7, 23, 100, 4, 22, 101, 1, 22,
   101, 3, 21, 102, 5, 20, 103, 7, 18, 105, 3, 20, 103, 15, 23, 100, 23, 25, 98, 23, 25, 98, 23,
   23, 100, 23, 24, 99, 24, 25, 98, 25, 25, 98, 25, 24, 99, 24, 25, 98, 25, 25, 98, 25, 26]
def n62b1A1 : List ℕ :=
  [10264, 655, 575, 10261, 737, 500, 10251, 822, 428, 10236, 908, 362, 10213, 998, 297, 10185,
   1090, 237, 10151, 1183, 184, 10109, 1277, 138, 10059, 1374, 90, 10008, 1473, 46, 9951, 1571,
   15, 9883, 1666, 3, 9800, 1759, 7, 9703, 1853, 5, 9611, 1947, 3, 9519, 2041, 1, 9427, 2134, 4,
   9331, 2227, 7, 9235, 2320, 10, 9139, 2414, 8, 9047, 2508, 6, 8955, 2600, 13, 8856, 2692, 20,
   8757, 2786, 18, 8665, 2879, 20, 8570, 2972, 22, 8475, 3065, 24, 8380, 3159, 22, 8288, 3253, 20,
   8196, 3347, 18, 8104, 3440, 20, 8009, 3534, 18, 7917, 3626, 23, 7820, 3717, 29, 7723, 3812, 24,
   7633, 3903, 30, 7536, 4000, 19, 7450, 4091, 25, 7353, 4186, 20, 7263, 4277, 26, 7166, 4371, 24,
   7074, 4462, 29, 6978, 4558, 22, 6889, 4649, 27, 6793, 4740, 32, 6697, 4834, 30, 6605, 4928, 28,
   6513, 5019, 33, 6417, 5111, 35, 6323, 5203, 37, 6229, 5295, 39, 6135, 5389, 37, 6043, 5483, 35,
   5951, 5580, 27, 5862, 5684, 7, 5778, 5778, 7, 5684, 5862, 27, 5580, 5951, 35, 5483, 6043, 37,
   5389, 6135, 39, 5295, 6229, 37, 5203, 6323, 35, 5111, 6417, 33, 5019, 6513, 28, 4928, 6605, 30,
   4834, 6697, 32, 4740, 6793, 27, 4649, 6889, 22, 4558, 6978, 29, 4462, 7074, 24, 4371, 7166, 26,
   4277, 7263, 20, 4186, 7353, 25, 4091, 7450, 19, 4000, 7536, 30, 3903, 7633, 24, 3812, 7723, 29,
   3717, 7820, 23, 3626, 7917, 18, 3534, 8009, 20, 3440, 8104, 18, 3347, 8196, 20, 3253, 8288, 22,
   3159, 8380, 24, 3065, 8475, 22, 2972, 8570, 20, 2879, 8665, 18, 2786, 8757, 20, 2692, 8856, 13,
   2600, 8955, 6, 2508, 9047, 8, 2414, 9139, 10, 2320, 9235, 7, 2227, 9331, 4, 2134, 9427, 1,
   2041, 9519, 3, 1947, 9611, 5, 1853, 9703, 7, 1759, 9800, 3, 1666, 9883, 15, 1571, 9951, 46,
   1473, 10008, 90, 1374, 10059, 138, 1277, 10109, 184, 1183, 10151, 237, 1090, 10185, 297, 998,
   10213, 362, 908, 10236, 428, 822, 10251, 500, 737, 10261, 575, 655]
def n62b1Q1 : List ℕ :=
  [106, 26, 23, 105, 30, 20, 105, 33, 18, 104, 38, 15, 105, 40, 12, 104, 44, 10, 103, 50, 8, 102,
   56, 6, 103, 55, 4, 103, 59, 2, 100, 69, 1, 96, 84, 1, 94, 98, 1, 95, 93, 1, 95, 93, 1, 95, 93,
   1, 94, 97, 1, 94, 97, 1, 94, 97, 1, 95, 93, 1, 95, 93, 1, 93, 100, 1, 93, 100, 1, 95, 93, 1,
   94, 96, 1, 94, 96, 1, 94, 96, 1, 95, 93, 1, 95, 93, 1, 95, 93, 1, 94, 96, 1, 95, 93, 1, 93, 98,
   1, 92, 98, 1, 96, 91, 1, 92, 98, 1, 98, 87, 1, 92, 98, 1, 96, 91, 1, 92, 98, 1, 95, 93, 1, 92,
   97, 1, 97, 90, 1, 92, 97, 1, 92, 97, 1, 95, 93, 1, 95, 93, 1, 92, 97, 1, 93, 95, 1, 93, 95, 1,
   93, 95, 1, 95, 93, 1, 95, 93, 1, 98, 90, 1, 105, 85, 1, 95, 95, 1, 85, 105, 1, 90, 98, 1, 93,
   95, 1, 93, 95, 1, 95, 93, 1, 95, 93, 1, 95, 93, 1, 97, 92, 1, 93, 95, 1, 93, 95, 1, 97, 92, 1,
   97, 92, 1, 90, 97, 1, 97, 92, 1, 93, 95, 1, 98, 92, 1, 91, 96, 1, 98, 92, 1, 87, 98, 1, 98, 92,
   1, 91, 96, 1, 98, 92, 1, 98, 93, 1, 93, 95, 1, 96, 94, 1, 93, 95, 1, 93, 95, 1, 93, 95, 1, 96,
   94, 1, 96, 94, 1, 96, 94, 1, 93, 95, 1, 100, 93, 1, 100, 93, 1, 93, 95, 1, 93, 95, 1, 97, 94,
   1, 97, 94, 1, 97, 94, 1, 93, 95, 1, 93, 95, 1, 93, 95, 1, 98, 94, 1, 84, 96, 1, 69, 100, 2, 59,
   103, 4, 55, 103, 6, 56, 102, 8, 50, 103, 10, 44, 104, 12, 40, 105, 15, 38, 104, 18, 33, 105,
   20, 30, 105, 23, 26]
theorem n62b1_1 : Row (2 * 62 - 1) 331 (1 * ((62 - 1) * (3 * 62 + 2))) n62b1G n62b1A1 n62b1Q1 := by
  decide +kernel
theorem n62b1_s1 : 2 * (∑ i ∈ range 331, per 331 n62b1A1 i) + 1 ≤ (2 * 62 ^ 2 - 1) * 331 * 1 := by
  decide +kernel

theorem case_n62b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 62 (t * ((62 - 1) * (3 * 62 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 62 331 1 1 (by norm_num) (by norm_num) (by norm_num) n62b1_1 n62b1_1
      (Nat.le_of_succ_le n62b1_s1) n62b1_s1 c

/-! ### r = 63, period 331 -/
def n63b1G : List ℕ :=
  [92, 33, 32, 92, 33, 32, 93, 32, 33, 92, 33, 34, 91, 34, 32, 93, 32, 30, 95, 30, 23, 98, 27, 20,
   104, 21, 15, 106, 19, 17, 107, 18, 16, 106, 19, 15, 104, 21, 8, 105, 20, 12, 104, 21, 16, 103,
   22, 20, 102, 23, 24, 99, 26, 18, 98, 27, 12, 99, 26, 15, 98, 27, 18, 97, 28, 21, 96, 29, 24,
   96, 29, 31, 94, 31, 34, 90, 35, 25, 90, 35, 20, 89, 36, 15, 91, 34, 21, 87, 38, 16, 88, 37, 18,
   87, 38, 20, 86, 39, 22, 85, 40, 24, 84, 41, 26, 84, 41, 31, 83, 42, 36, 82, 43, 41, 81, 44, 46,
   78, 47, 45, 76, 49, 41, 75, 50, 37, 75, 50, 36, 74, 51, 35, 73, 52, 34, 75, 50, 42, 74, 51, 50,
   70, 55, 49, 70, 55, 50, 69, 56, 51, 67, 58, 50, 64, 61, 43, 62, 63, 32, 60, 65, 18, 58, 67, 1,
   62, 62, 1, 67, 58, 18, 65, 60, 32, 63, 62, 43, 61, 64, 50, 58, 67, 51, 56, 69, 50, 55, 70, 49,
   55, 70, 50, 51, 74, 42, 50, 75, 34, 52, 73, 35, 51, 74, 36, 50, 75, 37, 50, 75, 41, 49, 76, 45,
   47, 78, 46, 44, 81, 41, 43, 82, 36, 42, 83, 31, 41, 84, 26, 41, 84, 24, 40, 85, 22, 39, 86, 20,
   38, 87, 18, 37, 88, 16, 38, 87, 21, 34, 91, 15, 36, 89, 20, 35, 90, 25, 35, 90, 34, 31, 94, 31,
   29, 96, 24, 29, 96, 21, 28, 97, 18, 27, 98, 15, 26, 99, 12, 27, 98, 18, 26, 99, 24, 23, 102,
   20, 22, 103, 16, 21, 104, 12, 20, 105, 8, 21, 104, 15, 19, 106, 16, 18, 107, 17, 19, 106, 15,
   21, 104, 20, 27, 98, 23, 30, 95, 30, 32, 93, 32, 34, 91, 34, 33, 92, 33, 32, 93, 32, 33, 92,
   32, 33]
def n63b1A1 : List ℕ :=
  [10571, 693, 599, 10569, 789, 508, 10561, 887, 422, 10546, 989, 337, 10526, 1095, 254, 10501,
   1200, 179, 10469, 1305, 112, 10430, 1407, 58, 10380, 1504, 30, 10310, 1600, 17, 10226, 1695,
   16, 10132, 1790, 15, 10038, 1886, 8, 9949, 1980, 12, 9851, 2074, 16, 9753, 2168, 20, 9655,
   2262, 24, 9557, 2358, 18, 9467, 2454, 12, 9377, 2548, 15, 9280, 2642, 18, 9183, 2736, 21, 9086,
   2830, 24, 8989, 2923, 31, 8889, 3017, 34, 8792, 3114, 25, 8704, 3210, 20, 8613, 3306, 15, 8522,
   3399, 21, 8423, 3495, 16, 8332, 3589, 18, 8236, 3683, 20, 8140, 3777, 22, 8044, 3871, 24, 7948,
   3965, 26, 7852, 4058, 31, 7754, 4151, 36, 7656, 4244, 41, 7558, 4337, 46, 7460, 4432, 45, 7366,
   4528, 41, 7274, 4624, 37, 7182, 4719, 36, 7088, 4814, 35, 6994, 4909, 34, 6900, 5000, 42, 6801,
   5091, 50, 6702, 5186, 49, 6608, 5280, 50, 6513, 5374, 51, 6418, 5469, 50, 6324, 5567, 43, 6233,
   5667, 32, 6144, 5769, 18, 6056, 5873, 1, 5969, 5969, 1, 5873, 6056, 18, 5769, 6144, 32, 5667,
   6233, 43, 5567, 6324, 50, 5469, 6418, 51, 5374, 6513, 50, 5280, 6608, 49, 5186, 6702, 50, 5091,
   6801, 42, 5000, 6900, 34, 4909, 6994, 35, 4814, 7088, 36, 4719, 7182, 37, 4624, 7274, 41, 4528,
   7366, 45, 4432, 7460, 46, 4337, 7558, 41, 4244, 7656, 36, 4151, 7754, 31, 4058, 7852, 26, 3965,
   7948, 24, 3871, 8044, 22, 3777, 8140, 20, 3683, 8236, 18, 3589, 8332, 16, 3495, 8423, 21, 3399,
   8522, 15, 3306, 8613, 20, 3210, 8704, 25, 3114, 8792, 34, 3017, 8889, 31, 2923, 8989, 24, 2830,
   9086, 21, 2736, 9183, 18, 2642, 9280, 15, 2548, 9377, 12, 2454, 9467, 18, 2358, 9557, 24, 2262,
   9655, 20, 2168, 9753, 16, 2074, 9851, 12, 1980, 9949, 8, 1886, 10038, 15, 1790, 10132, 16,
   1695, 10226, 17, 1600, 10310, 30, 1504, 10380, 58, 1407, 10430, 112, 1305, 10469, 179, 1200,
   10501, 254, 1095, 10526, 337, 989, 10546, 422, 887, 10561, 508, 789, 10569, 599, 693]
def n63b1Q1 : List ℕ :=
  [115, 21, 19, 115, 24, 16, 114, 28, 13, 115, 30, 10, 116, 33, 8, 113, 38, 6, 111, 44, 5, 107,
   53, 3, 100, 72, 2, 98, 85, 1, 96, 95, 1, 96, 95, 1, 97, 90, 1, 95, 99, 1, 95, 99, 1, 95, 99, 1,
   95, 99, 1, 97, 91, 1, 97, 91, 1, 95, 98, 1, 95, 98, 1, 95, 98, 1, 95, 98, 1, 94, 101, 1, 95,
   98, 1, 98, 89, 1, 97, 92, 1, 97, 92, 1, 94, 100, 1, 97, 92, 1, 95, 97, 1, 95, 97, 1, 95, 97, 1,
   95, 97, 1, 95, 97, 1, 94, 99, 1, 94, 99, 1, 94, 99, 1, 94, 99, 1, 96, 95, 1, 97, 93, 1, 97, 93,
   1, 96, 95, 1, 96, 95, 1, 96, 95, 1, 92, 100, 1, 92, 100, 1, 96, 95, 1, 95, 96, 1, 95, 96, 1,
   96, 95, 1, 99, 92, 1, 101, 90, 1, 103, 89, 1, 105, 88, 1, 97, 97, 1, 88, 105, 1, 89, 103, 1,
   90, 101, 1, 92, 99, 1, 95, 96, 1, 96, 95, 1, 96, 95, 1, 95, 96, 1, 100, 92, 1, 100, 92, 1, 95,
   96, 1, 95, 96, 1, 95, 96, 1, 93, 97, 1, 93, 97, 1, 95, 96, 1, 99, 94, 1, 99, 94, 1, 99, 94, 1,
   99, 94, 1, 97, 95, 1, 97, 95, 1, 97, 95, 1, 97, 95, 1, 97, 95, 1, 92, 97, 1, 100, 94, 1, 92,
   97, 1, 92, 97, 1, 89, 98, 1, 98, 95, 1, 101, 94, 1, 98, 95, 1, 98, 95, 1, 98, 95, 1, 98, 95, 1,
   91, 97, 1, 91, 97, 1, 99, 95, 1, 99, 95, 1, 99, 95, 1, 99, 95, 1, 90, 97, 1, 95, 96, 1, 95, 96,
   1, 85, 98, 2, 72, 100, 3, 53, 107, 5, 44, 111, 6, 38, 113, 8, 33, 116, 10, 30, 115, 13, 28,
   114, 16, 24, 115, 19, 21]
theorem n63b1_1 : Row (2 * 63 - 1) 331 (1 * ((63 - 1) * (3 * 63 + 2))) n63b1G n63b1A1 n63b1Q1 := by
  decide +kernel
theorem n63b1_s1 : 2 * (∑ i ∈ range 331, per 331 n63b1A1 i) + 1 ≤ (2 * 63 ^ 2 - 1) * 331 * 1 := by
  decide +kernel

theorem case_n63b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 63 (t * ((63 - 1) * (3 * 63 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 63 331 1 1 (by norm_num) (by norm_num) (by norm_num) n63b1_1 n63b1_1
      (Nat.le_of_succ_le n63b1_s1) n63b1_s1 c

/-! ### r = 64, period 340 -/
def n64b1G : List ℕ :=
  [28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28,
   28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28, 28, 99, 28,
   28, 99, 28, 28, 99, 28, 28, 99, 28, 1, 109, 17, 1, 108, 18, 1, 107, 19, 1, 106, 20, 1, 105, 21,
   1, 104, 22, 1, 103, 23, 1, 102, 24, 1, 101, 25, 1, 100, 26, 1, 99, 27, 1, 98, 28, 1, 97, 29, 1,
   96, 30, 1, 95, 31, 1, 94, 32, 1, 93, 33, 1, 92, 34, 1, 91, 35, 1, 90, 36, 1, 90, 37, 1, 89, 38,
   1, 88, 39, 1, 87, 40, 1, 86, 41, 1, 85, 42, 1, 84, 43, 1, 83, 44, 1, 82, 45, 1, 81, 46, 1, 80,
   47, 1, 79, 48, 1, 78, 49, 1, 77, 50, 1, 76, 51, 1, 75, 52, 1, 74, 53, 1, 73, 54, 1, 72, 55, 1,
   71, 56, 1, 70, 57, 1, 69, 58, 1, 68, 59, 1, 67, 60, 1, 66, 61, 1, 65, 62, 1, 64, 63, 1, 63, 64,
   1, 62, 65, 1, 61, 66, 1, 60, 67, 1, 59, 68, 1, 58, 69, 1, 57, 70, 1, 56, 71, 1, 55, 72, 1, 54,
   73, 1, 53, 74, 1, 52, 75, 1, 51, 76, 1, 50, 77, 1, 49, 78, 1, 48, 79, 1, 47, 80, 1, 46, 81, 1,
   45, 82, 1, 44, 83, 1, 43, 84, 1, 42, 85, 1, 41, 86, 1, 40, 87, 1, 39, 88, 1, 38, 89, 1, 37, 90,
   1, 36, 91, 1, 35, 92, 1, 34, 93, 1, 33, 94, 1, 32, 95, 1, 31, 96, 1, 30, 97, 1, 29, 98, 1, 28,
   99, 1, 27, 100, 1, 26, 101, 1, 25, 102, 1, 24, 103, 1, 23, 104, 1, 22, 104, 1, 21, 105, 1, 20,
   106, 1, 19, 107, 1, 18, 108, 1, 17, 109, 1]
def n64b1A1 : List ℕ :=
  [1559, 10718, 56, 1450, 10769, 114, 1344, 10814, 175, 1241, 10853, 239, 1141, 10886, 306, 1044,
   10913, 376, 950, 10934, 449, 859, 10949, 525, 771, 10958, 604, 686, 10961, 686, 604, 10958,
   771, 525, 10949, 859, 449, 10934, 950, 376, 10913, 1044, 306, 10886, 1141, 239, 10853, 1241,
   175, 10814, 1344, 114, 10769, 1450, 56, 10718, 1559, 1, 10663, 1656, 1, 10566, 1753, 1, 10469,
   1850, 1, 10372, 1947, 1, 10275, 2044, 1, 10178, 2141, 1, 10081, 2238, 1, 9984, 2335, 1, 9887,
   2432, 1, 9790, 2529, 1, 9693, 2626, 1, 9596, 2723, 1, 9499, 2820, 1, 9402, 2917, 1, 9305, 3014,
   1, 9208, 3111, 1, 9111, 3208, 1, 9014, 3305, 1, 8917, 3402, 1, 8820, 3499, 1, 8723, 3596, 1,
   8626, 3693, 1, 8529, 3790, 1, 8432, 3887, 1, 8335, 3984, 1, 8238, 4081, 1, 8141, 4178, 1, 8044,
   4275, 1, 7947, 4372, 1, 7850, 4469, 1, 7753, 4566, 1, 7656, 4663, 1, 7559, 4760, 1, 7462, 4857,
   1, 7365, 4954, 1, 7268, 5051, 1, 7171, 5148, 1, 7074, 5245, 1, 6977, 5342, 1, 6880, 5439, 1,
   6783, 5536, 1, 6686, 5633, 1, 6589, 5730, 1, 6492, 5827, 1, 6395, 5924, 1, 6298, 6021, 1, 6201,
   6118, 1, 6104, 6215, 1, 6007, 6312, 1, 5910, 6409, 1, 5813, 6506, 1, 5716, 6603, 1, 5619, 6700,
   1, 5522, 6797, 1, 5425, 6894, 1, 5328, 6991, 1, 5231, 7088, 1, 5134, 7185, 1, 5037, 7282, 1,
   4940, 7379, 1, 4843, 7476, 1, 4746, 7573, 1, 4649, 7670, 1, 4552, 7767, 1, 4455, 7864, 1, 4358,
   7961, 1, 4261, 8058, 1, 4164, 8155, 1, 4067, 8252, 1, 3970, 8349, 1, 3873, 8446, 1, 3776, 8543,
   1, 3679, 8640, 1, 3582, 8737, 1, 3485, 8834, 1, 3388, 8931, 1, 3291, 9028, 1, 3194, 9125, 1,
   3097, 9222, 1, 3000, 9319, 1, 2903, 9416, 1, 2806, 9513, 1, 2709, 9610, 1, 2612, 9707, 1, 2515,
   9804, 1, 2418, 9901, 1, 2321, 9998, 1, 2224, 10095, 1, 2127, 10192, 1, 2030, 10289, 1, 1933,
   10386, 1, 1836, 10483, 1, 1739, 10580, 1, 1642, 10677, 1]
def n64b1Q1 : List ℕ :=
  [56, 109, 2, 52, 109, 5, 48, 110, 7, 45, 110, 9, 41, 110, 11, 38, 111, 14, 34, 111, 17, 31, 111,
   19, 28, 111, 22, 25, 111, 25, 22, 111, 28, 19, 111, 31, 17, 111, 34, 14, 111, 38, 11, 110, 41,
   9, 110, 45, 7, 110, 48, 5, 109, 52, 2, 109, 56, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1,
   98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98,
   1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 98, 98, 1, 97, 98, 1, 97,
   98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1,
   97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98,
   1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97,
   98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1,
   97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98,
   1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97,
   98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1,
   97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98, 1, 97, 98,
   1, 97, 98, 1, 97, 98, 1, 97, 98, 1]
theorem n64b1_1 : Row (2 * 64 - 1) 340 (1 * ((64 - 1) * (3 * 64 + 2))) n64b1G n64b1A1 n64b1Q1 := by
  decide +kernel
theorem n64b1_s1 : 2 * (∑ i ∈ range 340, per 340 n64b1A1 i) + 1 ≤ (2 * 64 ^ 2 - 1) * 340 * 1 := by
  decide +kernel

theorem case_n64b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 64 (t * ((64 - 1) * (3 * 64 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 64 340 1 1 (by norm_num) (by norm_num) (by norm_num) n64b1_1 n64b1_1
      (Nat.le_of_succ_le n64b1_s1) n64b1_s1 c

/-! ### r = 65, period 343 -/
def n65b1G : List ℕ :=
  [102, 27, 32, 97, 32, 31, 98, 31, 30, 99, 30, 30, 99, 30, 29, 100, 29, 28, 101, 28, 27, 100, 29,
   26, 103, 26, 27, 102, 27, 20, 106, 23, 16, 108, 21, 19, 108, 21, 12, 107, 22, 5, 108, 21, 9,
   107, 22, 13, 106, 23, 17, 106, 23, 26, 103, 26, 25, 103, 26, 28, 100, 29, 22, 101, 28, 25, 100,
   29, 28, 99, 30, 31, 97, 32, 30, 97, 32, 33, 93, 36, 24, 93, 36, 19, 92, 37, 14, 94, 35, 20, 93,
   36, 26, 89, 40, 21, 90, 39, 23, 89, 40, 25, 88, 41, 27, 87, 42, 29, 87, 42, 34, 86, 43, 39, 85,
   44, 44, 84, 45, 49, 80, 49, 45, 79, 50, 41, 78, 51, 37, 82, 47, 49, 76, 53, 45, 76, 53, 44, 78,
   51, 52, 74, 55, 51, 76, 53, 59, 70, 59, 51, 72, 57, 52, 71, 58, 53, 71, 58, 58, 69, 60, 59, 64,
   65, 48, 63, 66, 37, 58, 71, 14, 64, 64, 14, 71, 58, 37, 66, 63, 48, 65, 64, 59, 60, 69, 58, 58,
   71, 53, 58, 71, 52, 57, 72, 51, 59, 70, 59, 53, 76, 51, 55, 74, 52, 51, 78, 44, 53, 76, 45, 53,
   76, 49, 47, 82, 37, 51, 78, 41, 50, 79, 45, 49, 80, 49, 45, 84, 44, 44, 85, 39, 43, 86, 34, 42,
   87, 29, 42, 87, 27, 41, 88, 25, 40, 89, 23, 39, 90, 21, 40, 89, 26, 36, 93, 20, 35, 94, 14, 37,
   92, 19, 36, 93, 24, 36, 93, 33, 32, 97, 30, 32, 97, 31, 30, 99, 28, 29, 100, 25, 28, 101, 22,
   29, 100, 28, 26, 103, 25, 26, 103, 26, 23, 106, 17, 23, 106, 13, 22, 107, 9, 21, 108, 5, 22,
   107, 12, 21, 108, 19, 21, 108, 16, 23, 106, 20, 27, 102, 27, 26, 103, 26, 29, 100, 27, 28, 101,
   28, 29, 100, 29, 30, 99, 30, 30, 99, 30, 31, 98, 31, 32, 97, 32, 27]
def n65b1A1 : List ℕ :=
  [11212, 753, 671, 11205, 848, 582, 11197, 944, 498, 11183, 1040, 420, 11162, 1139, 345, 11136,
   1239, 276, 11103, 1339, 214, 11063, 1442, 153, 11019, 1543, 106, 10963, 1647, 59, 10905, 1747,
   32, 10831, 1846, 19, 10744, 1945, 12, 10652, 2044, 5, 10560, 2141, 9, 10459, 2238, 13, 10358,
   2335, 17, 10257, 2431, 26, 10152, 2529, 25, 10055, 2626, 28, 9955, 2725, 22, 9862, 2822, 25,
   9762, 2919, 28, 9662, 3016, 31, 9562, 3114, 30, 9465, 3211, 33, 9365, 3311, 24, 9274, 3410, 19,
   9180, 3509, 14, 9086, 3605, 20, 8984, 3701, 26, 8882, 3800, 21, 8788, 3897, 23, 8689, 3994, 25,
   8590, 4091, 27, 8491, 4188, 29, 8392, 4284, 34, 8291, 4380, 39, 8190, 4476, 44, 8089, 4572, 49,
   7988, 4671, 45, 7893, 4770, 41, 7798, 4869, 37, 7703, 4962, 49, 7598, 5061, 45, 7503, 5159, 44,
   7406, 5253, 52, 7304, 5351, 51, 7207, 5445, 59, 7105, 5546, 51, 7012, 5643, 52, 6914, 5740, 53,
   6816, 5835, 58, 6716, 5932, 59, 6618, 6035, 48, 6526, 6138, 37, 6434, 6248, 14, 6347, 6347, 14,
   6248, 6434, 37, 6138, 6526, 48, 6035, 6618, 59, 5932, 6716, 58, 5835, 6816, 53, 5740, 6914, 52,
   5643, 7012, 51, 5546, 7105, 59, 5445, 7207, 51, 5351, 7304, 52, 5253, 7406, 44, 5159, 7503, 45,
   5061, 7598, 49, 4962, 7703, 37, 4869, 7798, 41, 4770, 7893, 45, 4671, 7988, 49, 4572, 8089, 44,
   4476, 8190, 39, 4380, 8291, 34, 4284, 8392, 29, 4188, 8491, 27, 4091, 8590, 25, 3994, 8689, 23,
   3897, 8788, 21, 3800, 8882, 26, 3701, 8984, 20, 3605, 9086, 14, 3509, 9180, 19, 3410, 9274, 24,
   3311, 9365, 33, 3211, 9465, 30, 3114, 9562, 31, 3016, 9662, 28, 2919, 9762, 25, 2822, 9862, 22,
   2725, 9955, 28, 2626, 10055, 25, 2529, 10152, 26, 2431, 10257, 17, 2335, 10358, 13, 2238,
   10459, 9, 2141, 10560, 5, 2044, 10652, 12, 1945, 10744, 19, 1846, 10831, 32, 1747, 10905, 59,
   1647, 10963, 106, 1543, 11019, 153, 1442, 11063, 214, 1339, 11103, 276, 1239, 11136, 345, 1139,
   11162, 420, 1040, 11183, 498, 944, 11197, 582, 848, 11205, 671, 753]
def n65b1Q1 : List ℕ :=
  [110, 28, 21, 116, 27, 19, 115, 31, 17, 113, 35, 14, 113, 38, 12, 112, 43, 10, 110, 48, 8, 111,
   50, 6, 107, 60, 4, 108, 61, 3, 103, 76, 2, 101, 88, 1, 100, 93, 1, 100, 93, 1, 98, 102, 1, 98,
   102, 1, 98, 102, 1, 97, 106, 1, 99, 98, 1, 98, 101, 1, 100, 94, 1, 98, 101, 1, 98, 101, 1, 98,
   101, 1, 99, 98, 1, 98, 101, 1, 101, 92, 1, 100, 95, 1, 100, 95, 1, 97, 103, 1, 97, 103, 1, 100,
   95, 1, 98, 100, 1, 98, 100, 1, 98, 100, 1, 98, 100, 1, 97, 102, 1, 97, 102, 1, 97, 102, 1, 97,
   102, 1, 100, 96, 1, 100, 96, 1, 100, 96, 1, 94, 106, 1, 100, 96, 1, 99, 98, 1, 95, 103, 1, 99,
   98, 1, 95, 103, 1, 102, 94, 1, 98, 99, 1, 98, 99, 1, 96, 101, 1, 98, 99, 1, 104, 93, 1, 104,
   93, 1, 111, 88, 1, 100, 100, 1, 88, 111, 1, 93, 104, 1, 93, 104, 1, 99, 98, 1, 101, 96, 1, 99,
   98, 1, 99, 98, 1, 94, 102, 1, 103, 95, 1, 98, 99, 1, 103, 95, 1, 98, 99, 1, 96, 100, 1, 106,
   94, 1, 96, 100, 1, 96, 100, 1, 96, 100, 1, 102, 97, 1, 102, 97, 1, 102, 97, 1, 102, 97, 1, 100,
   98, 1, 100, 98, 1, 100, 98, 1, 100, 98, 1, 95, 100, 1, 103, 97, 1, 103, 97, 1, 95, 100, 1, 95,
   100, 1, 92, 101, 1, 101, 98, 1, 98, 99, 1, 101, 98, 1, 101, 98, 1, 101, 98, 1, 94, 100, 1, 101,
   98, 1, 98, 99, 1, 106, 97, 1, 102, 98, 1, 102, 98, 1, 102, 98, 1, 93, 100, 1, 93, 100, 1, 88,
   101, 2, 76, 103, 3, 61, 108, 4, 60, 107, 6, 50, 111, 8, 48, 110, 10, 43, 112, 12, 38, 113, 14,
   35, 113, 17, 31, 115, 19, 27, 116, 21, 28]
theorem n65b1_1 : Row (2 * 65 - 1) 343 (1 * ((65 - 1) * (3 * 65 + 2))) n65b1G n65b1A1 n65b1Q1 := by
  decide +kernel
theorem n65b1_s1 : 2 * (∑ i ∈ range 343, per 343 n65b1A1 i) + 1 ≤ (2 * 65 ^ 2 - 1) * 343 * 1 := by
  decide +kernel

theorem case_n65b1 (t : ℕ) (ht : 1 ≤ t) : ¬ EvenConjAt 65 (t * ((65 - 1) * (3 * 65 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 1 + 1 :=
    ⟨t / 1 - 1, by omega⟩
  subst hc
  · exact finish 65 343 1 1 (by norm_num) (by norm_num) (by norm_num) n65b1_1 n65b1_1
      (Nat.le_of_succ_le n65b1_s1) n65b1_s1 c

def col2 : List (List ℕ) :=
  [[0, 0, 7],
   [1, 0, 0],
   [0, 7, 2],
   [8, 0, 5],
   [0, 2, 0],
   [3, 0, 0],
   [0, 7, 7],
   [6, 0, 0],
   [0, 0, 2],
   [3, 7, 0],
   [4, 0, 7],
   [0, 2, 0],
   [5, 0, 0],
   [0, 7, 7],
   [4, 0, 0],
   [0, 0, 2],
   [6, 6, 0],
   [0, 0, 8],
   [2, 2, 0],
   [0, 0, 6],
   [6, 6, 0],
   [0, 0, 4],
   [0, 4, 0],
   [6, 0, 6],
   [0, 6, 0],
   [2, 0, 2],
   [0, 8, 0],
   [6, 0, 6],
   [0, 2, 0],
   [4, 0, 0],
   [0, 7, 7],
   [5, 0, 0],
   [0, 2, 0],
   [7, 0, 4],
   [0, 7, 3],
   [2, 0, 0],
   [0, 0, 6],
   [7, 7, 0],
   [0, 0, 3],
   [0, 2, 0],
   [8, 0, 5],
   [0, 7, 2],
   [1, 0, 0],
   [0, 7, 0],
   [7, 0, 8],
   [0, 2, 0],
   [1, 0, 0],
   [0, 7, 7],
   [8, 0, 0],
   [0, 1, 1],
   [7, 0, 0],
   [0, 7, 7],
   [2, 0, 0],
   [0, 2, 0],
   [7, 0, 7],
   [0, 7, 0],
   [1, 0, 1],
   [0, 8, 0],
   [7, 0, 7],
   [0, 1, 0],
   [0, 0, 2],
   [8, 7, 0]]

theorem col2_row : CRow (2 * 2 - 1) 62 (2 * ((2 - 1) * (3 * 2 + 2))) 0 0 col2 := by
  decide +kernel

theorem case_col2 : ¬ EvenConjAt 2 (2 * ((2 - 1) * (3 * 2 + 2))) :=
  crefute 2 62 2 0 0 (by norm_num) (by norm_num) col2 col2_row (by decide +kernel)

def col6 : List (List ℕ) :=
  [[20, 0, 0, 0, 2, 20, 0, 20, 20, 20, 0],
   [0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1],
   [0, 0, 0, 0, 19, 19, 0, 18, 19, 19, 0],
   [19, 20, 20, 20, 0, 0, 20, 1, 0, 0, 20],
   [0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0],
   [0, 20, 0, 12, 0, 22, 22, 0, 0, 0, 0],
   [19, 0, 19, 7, 19, 0, 0, 19, 19, 19, 19],
   [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
   [0, 0, 15, 15, 0, 0, 0, 14, 14, 0, 0],
   [21, 22, 0, 0, 22, 22, 22, 1, 0, 22, 22],
   [0, 0, 3, 3, 0, 0, 0, 1, 3, 0, 0],
   [0, 0, 0, 0, 10, 10, 9, 0, 0, 10, 0],
   [23, 23, 23, 23, 0, 0, 0, 23, 23, 0, 23],
   [0, 0, 0, 0, 6, 6, 6, 0, 0, 5, 0],
   [6, 6, 0, 4, 0, 0, 0, 6, 0, 0, 0],
   [0, 0, 23, 0, 23, 23, 23, 0, 23, 23, 23],
   [10, 10, 0, 10, 0, 0, 0, 10, 0, 0, 0],
   [0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 3],
   [22, 22, 22, 22, 0, 0, 22, 1, 22, 21, 0],
   [0, 0, 0, 0, 15, 15, 0, 14, 0, 0, 15],
   [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 20, 20, 0, 20, 0, 4, 20, 20, 20, 16],
   [20, 0, 0, 20, 0, 20, 15, 0, 0, 0, 3],
   [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 8, 0, 19, 0, 19, 19, 0, 19, 19, 18],
   [21, 11, 21, 0, 21, 0, 0, 21, 0, 0, 1],
   [0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0],
   [21, 21, 16, 0, 1, 0, 21, 0, 0, 0, 21],
   [0, 0, 3, 19, 18, 19, 0, 19, 19, 19, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 20, 0, 20, 20, 0, 20, 0, 3, 0, 0],
   [20, 0, 20, 0, 0, 20, 0, 20, 15, 20, 20],
   [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 16, 0, 16, 16, 0, 16, 0, 0],
   [20, 22, 22, 0, 22, 0, 0, 22, 0, 22, 20],
   [0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0],
   [0, 11, 0, 0, 11, 0, 0, 0, 0, 11, 11],
   [23, 0, 23, 23, 0, 21, 23, 23, 23, 0, 0],
   [0, 5, 0, 0, 5, 0, 0, 0, 0, 5, 5],
   [0, 0, 7, 5, 0, 7, 0, 0, 7, 0, 0],
   [23, 23, 0, 0, 23, 0, 23, 23, 0, 23, 23],
   [0, 0, 9, 9, 0, 9, 0, 0, 9, 0, 0],
   [4, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0],
   [0, 0, 22, 2, 22, 22, 0, 22, 22, 22, 22],
   [14, 14, 0, 12, 0, 0, 14, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0],
   [21, 21, 0, 21, 21, 0, 17, 21, 0, 0, 21],
   [0, 0, 18, 0, 0, 18, 0, 0, 19, 19, 0],
   [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
   [20, 20, 0, 0, 20, 20, 20, 0, 20, 0, 5],
   [0, 0, 20, 20, 0, 0, 0, 20, 0, 18, 15],
   [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
   [0, 18, 16, 18, 0, 18, 18, 18, 0, 0, 0],
   [22, 0, 0, 0, 22, 0, 0, 0, 22, 22, 22],
   [0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0],
   [21, 0, 0, 0, 21, 0, 0, 0, 21, 21, 1],
   [0, 19, 19, 19, 0, 18, 18, 19, 0, 0, 18],
   [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0],
   [0, 16, 0, 17, 0, 0, 0, 17, 0, 0, 17],
   [21, 0, 21, 0, 21, 21, 20, 0, 21, 21, 0],
   [0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 2],
   [12, 0, 10, 0, 0, 13, 13, 0, 0, 0, 0],
   [0, 22, 3, 22, 22, 0, 0, 22, 22, 22, 22],
   [5, 0, 2, 0, 0, 5, 5, 0, 0, 0, 0],
   [0, 8, 0, 8, 7, 0, 0, 8, 0, 0, 0],
   [23, 0, 23, 0, 0, 23, 23, 0, 23, 23, 22],
   [0, 8, 0, 8, 8, 0, 0, 8, 0, 0, 0],
   [5, 0, 5, 0, 0, 5, 0, 0, 0, 0, 1],
   [0, 22, 0, 22, 22, 0, 22, 22, 22, 22, 3],
   [13, 0, 13, 0, 0, 13, 0, 0, 0, 0, 10],
   [0, 2, 0, 0, 0, 0, 2, 2, 0, 1, 0],
   [21, 0, 21, 20, 21, 21, 0, 0, 21, 0, 21],
   [0, 17, 0, 0, 0, 0, 17, 17, 0, 17, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1],
   [19, 18, 0, 17, 0, 19, 19, 19, 0, 19, 0],
   [0, 0, 21, 2, 21, 0, 0, 0, 21, 0, 21],
   [0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0],
   [15, 0, 15, 20, 20, 0, 0, 0, 20, 0, 20],
   [5, 20, 0, 0, 0, 20, 20, 20, 0, 20, 0],
   [0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1],
   [21, 21, 0, 0, 0, 21, 0, 21, 0, 7, 0],
   [0, 0, 19, 19, 19, 0, 19, 0, 18, 12, 19],
   [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 13, 0, 20, 20, 0, 20, 0, 0],
   [20, 20, 20, 7, 20, 0, 0, 17, 0, 20, 20],
   [0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0],
   [0, 0, 0, 0, 14, 0, 0, 14, 0, 12, 14],
   [19, 23, 23, 23, 0, 23, 23, 0, 23, 0, 0],
   [0, 0, 0, 0, 3, 0, 0, 3, 0, 3, 3],
   [7, 9, 0, 9, 0, 9, 0, 0, 0, 0, 0],
   [2, 0, 23, 0, 23, 0, 23, 23, 23, 23, 23],
   [5, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0],
   [0, 0, 3, 0, 5, 0, 0, 0, 0, 5, 5],
   [23, 23, 0, 23, 0, 23, 23, 23, 23, 0, 0],
   [0, 0, 11, 0, 11, 0, 0, 0, 0, 11, 11],
   [0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0],
   [21, 21, 21, 21, 21, 0, 0, 21, 0, 21, 5],
   [0, 0, 0, 0, 0, 17, 17, 0, 17, 0, 12],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
   [20, 20, 0, 18, 18, 20, 0, 0, 20, 0, 20],
   [0, 0, 20, 2, 0, 0, 20, 20, 0, 20, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
   [4, 19, 19, 0, 0, 19, 0, 19, 0, 19, 18],
   [15, 0, 0, 21, 21, 0, 21, 0, 21, 0, 1],
   [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0],
   [4, 21, 0, 21, 21, 0, 0, 0, 21, 0, 9],
   [15, 0, 19, 0, 0, 19, 19, 19, 0, 19, 10],
   [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
   [0, 20, 0, 0, 19, 0, 0, 0, 0, 20, 20],
   [20, 0, 20, 20, 0, 20, 20, 20, 19, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
   [15, 15, 0, 0, 0, 0, 0, 0, 15, 0, 15],
   [0, 0, 22, 22, 21, 22, 22, 22, 0, 22, 0],
   [0, 3, 0, 0, 0, 0, 0, 0, 3, 0, 3],
   [8, 0, 11, 0, 11, 0, 0, 11, 0, 0, 0],
   [0, 23, 0, 23, 0, 23, 23, 0, 23, 23, 23],
   [6, 0, 4, 0, 6, 0, 0, 5, 0, 0, 0],
   [0, 6, 0, 6, 0, 6, 0, 0, 0, 6, 0],
   [23, 0, 23, 0, 23, 0, 23, 23, 23, 0, 23],
   [0, 9, 0, 10, 0, 10, 0, 0, 0, 9, 0],
   [3, 0, 2, 0, 3, 0, 0, 3, 0, 0, 0],
   [0, 22, 1, 22, 0, 22, 22, 0, 22, 22, 21],
   [15, 0, 12, 0, 15, 0, 0, 15, 0, 0, 0],
   [0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0],
   [20, 0, 20, 20, 20, 0, 0, 20, 20, 0, 20],
   [0, 19, 0, 0, 0, 19, 19, 0, 0, 19, 0],
   [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
   [18, 9, 0, 0, 0, 0, 19, 19, 19, 19, 19],
   [0, 10, 21, 21, 21, 21, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1],
   [0, 20, 2, 20, 20, 20, 0, 0, 0, 20, 0],
   [17, 0, 18, 0, 0, 0, 20, 20, 18, 0, 20],
   [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0],
   [21, 0, 21, 0, 0, 0, 0, 20, 0, 0, 21],
   [0, 19, 0, 19, 19, 19, 19, 0, 19, 19, 0],
   [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1],
   [8, 0, 0, 19, 0, 19, 0, 0, 19, 0, 0],
   [11, 20, 20, 0, 20, 0, 20, 20, 0, 20, 20],
   [0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0],
   [11, 12, 12, 12, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 23, 23, 23, 23, 23, 23, 23],
   [3, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7],
   [24, 24, 24, 24, 24, 23, 21, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8],
   [3, 0, 3, 3, 0, 3, 0, 0, 0, 0, 0],
   [0, 23, 0, 0, 23, 0, 23, 23, 23, 23, 21],
   [13, 0, 13, 13, 0, 13, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
   [7, 20, 20, 20, 0, 0, 0, 20, 20, 20, 20],
   [13, 0, 0, 0, 18, 20, 20, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 19, 0, 19, 19, 19, 0, 14, 19, 0, 19],
   [21, 0, 21, 0, 0, 0, 21, 5, 0, 21, 0],
   [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0],
   [21, 0, 0, 21, 0, 0, 3, 21, 0, 21, 21],
   [0, 18, 19, 0, 18, 19, 16, 0, 19, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   [18, 18, 18, 18, 0, 18, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 21, 0, 21, 21, 21, 21, 21],
   [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 2, 0, 0, 2, 22, 22, 22],
   [19, 18, 19, 19, 17, 19, 19, 17, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 13, 13, 13, 0, 0, 0, 13, 0, 0],
   [21, 23, 0, 0, 0, 23, 23, 23, 0, 23, 23],
   [0, 0, 3, 3, 3, 0, 0, 0, 3, 0, 0],
   [8, 8, 0, 0, 0, 0, 8, 0, 0, 0, 8],
   [0, 0, 24, 23, 24, 21, 0, 24, 24, 24, 0],
   [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7],
   [0, 0, 3, 0, 4, 4, 0, 0, 4, 0, 0],
   [23, 23, 0, 23, 0, 0, 23, 23, 0, 23, 23],
   [0, 0, 12, 0, 12, 12, 0, 0, 11, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2],
   [20, 20, 20, 20, 20, 20, 20, 0, 0, 11, 0],
   [0, 0, 0, 0, 0, 0, 0, 19, 19, 8, 19],
   [0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0],
   [19, 0, 0, 0, 19, 19, 0, 19, 19, 19, 19],
   [0, 20, 21, 21, 0, 0, 21, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0],
   [0, 20, 20, 20, 18, 0, 20, 0, 0, 0, 15]]

theorem col6_row : CRow (2 * 6 - 1) 181 (2 * ((6 - 1) * (3 * 6 + 2))) 0 1 col6 := by
  decide +kernel

theorem case_col6 : ¬ EvenConjAt 6 (2 * ((6 - 1) * (3 * 6 + 2))) :=
  crefute 6 181 2 0 1 (by norm_num) (by norm_num) col6 col6_row (by decide +kernel)

def col11 : List (List ℕ) :=
  [[18, 18, 4, 18, 18, 18, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 11, 0, 0, 0, 0, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17],
   [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 16, 0, 0, 16, 2, 16, 16, 0, 16, 0, 16],
   [18, 18, 18, 18, 18, 18, 18, 18, 0, 18, 0, 18, 18, 0, 13, 0, 0, 18, 0, 18, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1],
   [14, 0, 14, 14, 14, 13, 14, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 19, 0, 0, 0, 1, 0, 0, 19, 19, 19, 19, 19, 19, 18, 18, 18, 18, 18, 18, 18],
   [2, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 10, 0, 10, 10, 0, 10, 10, 10, 0, 0],
   [21, 21, 21, 21, 21, 21, 21, 21, 20, 0, 0, 0, 20, 0, 0, 20, 0, 0, 0, 20, 20],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 3, 3, 0, 3, 3, 2, 0, 0],
   [8, 8, 8, 8, 8, 8, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21],
   [5, 5, 5, 5, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 6, 6, 6, 0, 6, 6, 4],
   [21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 0, 21, 21, 0, 0, 0, 21, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7, 7, 7, 0, 7, 7, 2],
   [4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20],
   [9, 9, 9, 9, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, 3, 0, 3, 3, 2, 0, 0, 0],
   [19, 19, 19, 19, 19, 19, 19, 19, 0, 0, 19, 0, 19, 0, 19, 0, 0, 0, 19, 19, 18],
   [0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 0, 12, 0, 12, 0, 12, 12, 12, 0, 0, 0],
   [2, 2, 2, 2, 0, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 19, 0, 0, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 8],
   [14, 14, 14, 14, 0, 14, 14, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
   [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0],
   [18, 9, 18, 18, 18, 18, 18, 18, 0, 0, 18, 18, 0, 0, 18, 0, 0, 18, 18, 0, 18],
   [0, 5, 0, 0, 0, 0, 0, 0, 16, 16, 0, 0, 16, 16, 0, 16, 16, 0, 0, 16, 0],
   [1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19],
   [15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 0, 0, 17, 0, 0, 0, 0, 17, 0, 17, 10],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 18, 18, 0, 18, 18, 18, 18, 0, 18, 0, 7],
   [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 10, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17],
   [18, 18, 18, 18, 18, 18, 18, 18, 5, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0],
   [17, 17, 10, 17, 17, 17, 17, 17, 0, 17, 0, 17, 0, 0, 0, 17, 0, 0, 0, 0, 0],
   [0, 0, 3, 0, 0, 0, 0, 0, 18, 0, 18, 0, 18, 18, 18, 0, 18, 18, 18, 18, 18],
   [1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 18, 18, 18, 18, 18, 18, 0, 0, 18, 1, 0, 18, 18],
   [17, 17, 17, 17, 17, 17, 17, 17, 0, 0, 0, 0, 0, 0, 17, 17, 0, 13, 17, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
   [18, 18, 18, 18, 18, 3, 18, 18, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 13, 0, 0, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17],
   [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 15, 15, 15, 15, 15, 11, 15, 0, 15, 0, 0],
   [19, 19, 19, 19, 19, 19, 19, 19, 0, 19, 0, 0, 0, 0, 0, 3, 0, 19, 0, 19, 19],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0],
   [16, 1, 16, 16, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 12, 0, 0, 0, 0, 0, 0, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18],
   [2, 0, 2, 0, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 14, 14, 14, 0, 0, 14, 14, 13, 0, 0, 0, 1, 13],
   [19, 19, 19, 19, 19, 19, 19, 19, 0, 0, 0, 19, 19, 0, 0, 0, 19, 19, 19, 11, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2],
   [0, 14, 14, 13, 13, 0, 13, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [18, 0, 0, 0, 0, 18, 0, 0, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18],
   [0, 3, 3, 3, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 9, 9, 0, 0, 9, 0, 0, 9, 0, 9],
   [20, 20, 20, 20, 20, 20, 20, 20, 20, 0, 0, 0, 0, 20, 20, 0, 19, 19, 0, 19, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 0, 0, 4, 0, 0, 4, 0, 4],
   [7, 7, 7, 7, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 20, 0, 0, 0, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20],
   [6, 6, 6, 6, 0, 6, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 0, 5, 0, 0, 5, 5, 5, 0],
   [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 0, 0, 0, 20, 0, 20, 20, 0, 0, 0, 19],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 0, 8, 0, 0, 8, 8, 8, 0],
   [3, 3, 3, 3, 3, 3, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21],
   [10, 10, 10, 10, 10, 10, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0, 2, 2],
   [19, 19, 19, 19, 19, 19, 19, 19, 0, 19, 19, 0, 0, 19, 19, 19, 0, 0, 19, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 13, 13, 0, 0, 0, 13, 13, 0, 13, 13],
   [1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 17, 0, 0, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 16],
   [18, 18, 18, 0, 18, 17, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0],
   [17, 17, 17, 17, 17, 17, 17, 16, 17, 0, 17, 0, 0, 0, 17, 0, 17, 0, 17, 0, 17],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 18, 0, 18, 18, 17, 0, 17, 0, 17, 0, 17, 0],
   [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 16, 0, 17, 17],
   [18, 18, 17, 17, 17, 17, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 17, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1],
   [17, 17, 17, 17, 17, 17, 16, 17, 0, 17, 17, 0, 0, 0, 0, 0, 0, 17, 17, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 18, 0, 0, 17, 17, 17, 17, 17, 17, 0, 0, 17, 17],
   [1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 17, 0, 17, 0, 0, 17, 17, 17, 17, 17, 17, 16, 0, 17, 17],
   [17, 17, 17, 17, 17, 17, 0, 17, 0, 17, 17, 0, 0, 0, 0, 0, 0, 1, 17, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1],
   [17, 17, 17, 17, 17, 17, 0, 17, 0, 17, 17, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0],
   [0, 0, 0, 0, 0, 0, 17, 0, 17, 0, 0, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17],
   [1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 2, 19, 19, 19, 0, 19, 19, 0, 19, 19],
   [16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 13, 0, 0, 0, 16, 0, 0, 16, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1],
   [18, 18, 18, 18, 18, 18, 13, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17],
   [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 18, 0, 0, 0, 18, 0, 18, 0, 15, 18, 18],
   [17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 0, 17, 17, 17, 0, 17, 0, 17, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1],
   [16, 16, 16, 16, 11, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 2, 0, 0, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18],
   [2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 13, 13, 0, 0, 13, 13, 0, 0, 0, 13],
   [19, 19, 19, 19, 19, 19, 19, 19, 19, 0, 0, 0, 0, 19, 19, 0, 0, 19, 19, 18, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 1],
   [10, 10, 10, 4, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21],
   [3, 3, 3, 2, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 0, 8, 8, 8, 0, 0, 8],
   [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 0, 0, 0, 20, 0, 0, 0, 20, 19, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 0, 5, 5, 5, 0, 0, 5],
   [6, 6, 6, 6, 0, 6, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 20, 0, 0, 0, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20],
   [7, 7, 7, 7, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 4, 4, 0, 0, 4, 4, 0, 0],
   [20, 20, 20, 20, 20, 20, 20, 20, 20, 0, 0, 0, 20, 0, 0, 20, 19, 0, 0, 19, 19],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 9, 0, 9, 9, 0, 0, 9, 9, 0, 0],
   [3, 3, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 22, 22, 6, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
   [10, 10, 10, 10, 10, 10, 10, 10, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1],
   [18, 18, 18, 18, 9, 18, 18, 18, 0, 18, 18, 0, 18, 18, 0, 0, 0, 18, 18, 18, 0],
   [0, 0, 0, 0, 5, 0, 0, 0, 16, 0, 0, 16, 0, 0, 16, 16, 16, 0, 0, 0, 16],
   [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [17, 0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 17, 8, 17, 17, 17, 17, 17, 17, 17, 17],
   [0, 18, 18, 18, 18, 18, 18, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1],
   [17, 8, 17, 17, 17, 17, 17, 17, 0, 17, 0, 17, 17, 0, 0, 0, 17, 17, 17, 0, 0],
   [0, 7, 0, 0, 0, 0, 0, 0, 18, 0, 18, 0, 0, 18, 18, 18, 0, 0, 0, 18, 18],
   [1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 8, 17, 17],
   [18, 18, 18, 18, 18, 18, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0],
   [16, 16, 16, 16, 16, 16, 16, 16, 0, 0, 0, 0, 16, 16, 16, 0, 0, 16, 0, 0, 3],
   [0, 0, 0, 0, 0, 0, 0, 0, 19, 19, 19, 19, 0, 0, 0, 19, 19, 0, 19, 19, 12],
   [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 0, 0, 17, 17, 17, 17, 17, 17, 7],
   [17, 17, 17, 17, 17, 17, 17, 17, 0, 0, 0, 0, 17, 17, 0, 0, 0, 0, 0, 0, 10],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0],
   [19, 19, 19, 19, 19, 9, 19, 19, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 6, 0, 0, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 16, 16],
   [1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 18, 18, 18, 18, 0, 18, 18, 0, 2, 18],
   [17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 0, 0, 0, 0, 17, 0, 0, 17, 11, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0]]

theorem col11_row : CRow (2 * 11 - 1) 150 (1 * ((11 - 1) * (3 * 11 + 2))) 0 8 col11 := by
  decide +kernel

theorem case_col11 : ¬ EvenConjAt 11 (1 * ((11 - 1) * (3 * 11 + 2))) :=
  crefute 11 150 1 0 8 (by norm_num) (by norm_num) col11 col11_row (by decide +kernel)

/-- **Main theorem.** Let `r ≥ 2`, `t ≥ 1` and `d = t (r-1)(3r+2)`. Part (i) of the conjecture of
Erdős, Pach, Pollack and Tuza (Erdős Problem 612) is false for `K_{2r}`-free graphs of minimum
degree exactly `d`, except possibly when `t = 1` and `r ≤ 10`, or `t = 2` and `3 ≤ r ≤ 5`. -/
theorem erdos612_even_false_all (r t : ℕ) (hr : 2 ≤ r) (ht : 1 ≤ t)
    (h1 : t = 1 → 11 ≤ r) (h2 : t = 2 → r = 2 ∨ 6 ≤ r) :
    ¬ EvenConjAt r (t * ((r - 1) * (3 * r + 2))) := by
  rcases le_or_gt 66 r with h | h
  · exact large r t h ht
  rcases le_or_gt 12 r with h' | h'
  · interval_cases r
    · exact case_n12b1 t ht
    · exact case_n13b1 t ht
    · exact case_n14b1 t ht
    · exact case_n15b1 t ht
    · exact case_n16b1 t ht
    · exact case_n17b1 t ht
    · exact case_n18b1 t ht
    · exact case_n19b1 t ht
    · exact case_n20b1 t ht
    · exact case_n21b1 t ht
    · exact case_n22b1 t ht
    · exact case_n23b1 t ht
    · exact case_n24b1 t ht
    · exact case_n25b1 t ht
    · exact case_n26b1 t ht
    · exact case_n27b1 t ht
    · exact case_n28b1 t ht
    · exact case_n29b1 t ht
    · exact case_n30b1 t ht
    · exact case_n31b1 t ht
    · exact case_n32b1 t ht
    · exact case_n33b1 t ht
    · exact case_n34b1 t ht
    · exact case_n35b1 t ht
    · exact case_n36b1 t ht
    · exact case_n37b1 t ht
    · exact case_n38b1 t ht
    · exact case_n39b1 t ht
    · exact case_n40b1 t ht
    · exact case_n41b1 t ht
    · exact case_n42b1 t ht
    · exact case_n43b1 t ht
    · exact case_n44b1 t ht
    · exact case_n45b1 t ht
    · exact case_n46b1 t ht
    · exact case_n47b1 t ht
    · exact case_n48b1 t ht
    · exact case_n49b1 t ht
    · exact case_n50b1 t ht
    · exact case_n51b1 t ht
    · exact case_n52b1 t ht
    · exact case_n53b1 t ht
    · exact case_n54b1 t ht
    · exact case_n55b1 t ht
    · exact case_n56b1 t ht
    · exact case_n57b1 t ht
    · exact case_n58b1 t ht
    · exact case_n59b1 t ht
    · exact case_n60b1 t ht
    · exact case_n61b1 t ht
    · exact case_n62b1 t ht
    · exact case_n63b1 t ht
    · exact case_n64b1 t ht
    · exact case_n65b1 t ht
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · have : r = 11 := by
      have := h1 rfl
      omega
    subst this
    exact case_col11
  replace ht2 : 2 ≤ t := ht2
  interval_cases r
  · rcases Nat.eq_or_lt_of_le ht2 with rfl | ht3
    · exact case_col2
    exact case_r2 t ht3
  · have ht3 : 3 ≤ t := by
      by_contra hc
      have := h2 (by omega)
      omega
    exact case_r3 t ht3
  · have ht3 : 3 ≤ t := by
      by_contra hc
      have := h2 (by omega)
      omega
    rcases Nat.eq_or_lt_of_le ht3 with rfl | h
    · exact case_r4s
    · exact case_r4 t h
  · have ht3 : 3 ≤ t := by
      by_contra hc
      have := h2 (by omega)
      omega
    rcases Nat.eq_or_lt_of_le ht3 with rfl | h
    · exact case_r5s
    · exact case_r5 t h
  · rcases Nat.eq_or_lt_of_le ht2 with rfl | ht3
    · exact case_col6
    exact case_r6 t ht3
  · rcases Nat.eq_or_lt_of_le ht2 with rfl | h
    · exact case_n7b2
    · exact case_n7b3 t h
  · exact case_n8b2 t ht2
  · exact case_n9b2 t ht2
  · exact case_n10b2 t ht2
  · exact case_n11b2 t ht2

/-- For `r ≥ 11` the conjectured bound fails for every admissible degree. -/
theorem erdos612_even_false_large (r d : ℕ) (hr : 11 ≤ r) (hd : 0 < d)
    (hdvd : (r - 1) * (3 * r + 2) ∣ d) : ¬ EvenConjAt r d := by
  obtain ⟨t, rfl⟩ := hdvd
  rw [Nat.mul_comm]
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp at hd
    · exact h
  exact erdos612_even_false_all r t (by omega) ht (fun _ => hr) (fun _ => Or.inr (by omega))

/-! ## The two local conditions on distance layers -/

/-- condition (S): layer sizes `b, c, e`, clique number `s` of the middle layer -/
def condS (d b c e s : ℕ) : Prop := s * d ≤ s * (b + e) + (s - 1) * c

/-- condition (P): layer sizes `b, c, e, f`, clique numbers `s` of `c` and `v` of `e` -/
def condP (k d b c e f s v : ℕ) : Prop :=
  (∃ y ∈ range (k + 1), y ≤ v ∧ s + y ≤ k ∧
    (s + y) * d ≤ s * b + (s + y - 1) * (c + e) + y * f) ∧
  (∃ y ∈ range (k + 1), y ≤ s ∧ y + v ≤ k ∧
    (y + v) * d ≤ y * b + (y + v - 1) * (c + e) + v * f)

instance (d b c e s : ℕ) : Decidable (condS d b c e s) := by unfold condS; infer_instance
instance (k d b c e f s v : ℕ) : Decidable (condP k d b c e f s v) := by
  unfold condP; infer_instance

section graph
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- a clique whose vertices lie in layers `j+1`, `j+2`: degree sum against layer sizes -/
theorem degsum (lay : V → ℕ) (hlay : ∀ u v, G.Adj u v → lay u ≤ lay v + 1) (K : Finset V)
    (j c0 c1 c2 c3 : ℕ) (hK : ∀ v ∈ K, lay v = j + 1 ∨ lay v = j + 2)
    (h0 : ∀ w, lay w = j → (K.filter (fun v => G.Adj v w)).card ≤ c0)
    (h1 : ∀ w, lay w = j + 1 → (K.filter (fun v => G.Adj v w)).card ≤ c1)
    (h2 : ∀ w, lay w = j + 2 → (K.filter (fun v => G.Adj v w)).card ≤ c2)
    (h3 : ∀ w, lay w = j + 3 → (K.filter (fun v => G.Adj v w)).card ≤ c3) :
    ∑ v ∈ K, G.degree v ≤ c0 * (univ.filter (fun v => lay v = j)).card
      + c1 * (univ.filter (fun v => lay v = j + 1)).card
      + c2 * (univ.filter (fun v => lay v = j + 2)).card
      + c3 * (univ.filter (fun v => lay v = j + 3)).card := by
  have e1 : ∑ v ∈ K, G.degree v = ∑ w : V, (K.filter (fun v => G.Adj v w)).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter]
    congr 1
    ext w; simp
  rw [e1]
  have e2 : ∀ w ∈ (univ : Finset V), (K.filter (fun v => G.Adj v w)).card ≤
      c0 * (if lay w = j then 1 else 0) + c1 * (if lay w = j + 1 then 1 else 0)
      + c2 * (if lay w = j + 2 then 1 else 0) + c3 * (if lay w = j + 3 then 1 else 0) := by
    intro w _
    by_cases a0 : lay w = j
    · have := h0 w a0; simp [a0]; omega
    by_cases a1 : lay w = j + 1
    · have := h1 w a1; simp [a1]; omega
    by_cases a2 : lay w = j + 2
    · have := h2 w a2; simp [a2]; omega
    by_cases a3 : lay w = j + 3
    · have := h3 w a3; simp [a3]; omega
    have : K.filter (fun v => G.Adj v w) = ∅ := by
      rw [filter_eq_empty_iff]
      intro v hv hvw
      have b1 := hlay v w hvw
      have b2 := hlay w v hvw.symm
      rcases hK v hv with h | h <;> omega
    rw [this]; simp
  refine (sum_le_sum e2).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum, ← card_filter]

open Classical in
theorem exists_layers_first {k d : ℕ} (hc : G.Connected) (hcl : G.CliqueFree (k + 1))
    (hd : ∀ v, d ≤ G.degree v) : ∃ n s : ℕ → ℕ,
      d ≤ n 1 ∧
      (∑ i ∈ range (G.diam + 1), n i ≤ Fintype.card V) ∧
      (∀ i ≤ G.diam, 1 ≤ s i ∧ s i ≤ k ∧ s i ≤ n i) ∧
      (∀ j, condS d (n j) (n (j + 1)) (n (j + 2)) (s (j + 1))) ∧
      (∀ j, condP k d (n j) (n (j + 1)) (n (j + 2)) (n (j + 3)) (s (j + 1)) (s (j + 2))) := by
  have : Nonempty V := hc.nonempty
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  set lay : V → ℕ := fun v => G.dist x v with hlaydef
  have hlay : ∀ u v, G.Adj u v → lay u ≤ lay v + 1 := by
    intro u v h
    have h1 := hc.dist_triangle (u := x) (v := v) (w := u)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 h.symm] at h1
    exact h1
  let L : ℕ → Finset V := fun i => univ.filter (fun v => lay v = i)
  have memL : ∀ i v, v ∈ L i ↔ lay v = i := by intro i v; simp [L]
  -- a largest clique in each layer
  have hK : ∀ i, ∃ K : Finset V, K ⊆ L i ∧ G.IsClique (K : Set V) ∧
      ∀ K' : Finset V, K' ⊆ L i → G.IsClique (K' : Set V) → K'.card ≤ K.card := by
    intro i
    obtain ⟨K, hK, hmax⟩ := exists_max_image ((L i).powerset.filter
      (fun K : Finset V => G.IsClique (K : Set V))) card ⟨∅, by simp⟩
    rw [mem_filter, mem_powerset] at hK
    exact ⟨K, hK.1, hK.2, fun K' h1 h2 => hmax K' (by
      rw [mem_filter, mem_powerset]; exact ⟨h1, h2⟩)⟩
  choose K hKL hKc hKm using hK
  have hle : ∀ K' : Finset V, G.IsClique (K' : Set V) → K'.card ≤ k := by
    intro K' h
    by_contra hcon
    obtain ⟨K'', h1, h2⟩ := exists_subset_card_eq (show k + 1 ≤ K'.card by omega)
    exact hcl K'' ⟨h.subset (by exact_mod_cast h1), h2⟩
  -- extension of a clique inside two layers
  have hext : ∀ j, ∀ K0 : Finset V, K0 ⊆ L (j + 1) ∪ L (j + 2) → G.IsClique (K0 : Set V) →
      ∃ K1 : Finset V, K0 ⊆ K1 ∧ K1 ⊆ L (j + 1) ∪ L (j + 2) ∧ G.IsClique (K1 : Set V) ∧
        K1.card * d ≤ (K1 ∩ L (j + 1)).card * (L j).card
          + (K1.card - 1) * ((L (j + 1)).card + (L (j + 2)).card)
          + (K1 ∩ L (j + 2)).card * (L (j + 3)).card := by
    intro j K0 h0 h0c
    obtain ⟨K1, hK1, hmax⟩ := exists_max_image ((L (j + 1) ∪ L (j + 2)).powerset.filter
      (fun K : Finset V => K0 ⊆ K ∧ G.IsClique (K : Set V))) card ⟨K0, by
        rw [mem_filter, mem_powerset]; exact ⟨h0, Subset.refl _, h0c⟩⟩
    rw [mem_filter, mem_powerset] at hK1
    obtain ⟨hs, h01, hcK⟩ := hK1
    refine ⟨K1, h01, hs, hcK, ?_⟩
    have hmem : ∀ v ∈ K1, lay v = j + 1 ∨ lay v = j + 2 := by
      intro v hv
      have := hs hv
      rwa [mem_union, memL, memL] at this
    have hin : ∀ w ∈ L (j + 1) ∪ L (j + 2),
        (K1.filter (fun v => G.Adj v w)).card ≤ K1.card - 1 := by
      intro w hw
      by_cases hwK : w ∈ K1
      · rw [← card_erase_of_mem hwK]
        refine card_le_card fun v hv => ?_
        rw [mem_filter] at hv
        exact mem_erase.2 ⟨hv.2.ne, hv.1⟩
      · by_contra hcon
        have hall : K1.filter (fun v => G.Adj v w) = K1 := by
          refine eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have hins : G.IsClique ((insert w K1 : Finset V) : Set V) := by
          rw [coe_insert, SimpleGraph.isClique_insert]
          refine ⟨hcK, fun v hv _ => ?_⟩
          have : v ∈ K1.filter (fun v => G.Adj v w) := by rw [hall]; exact mem_coe.1 hv
          exact (mem_filter.1 this).2.symm
        have := hmax (insert w K1) (by
          rw [mem_filter, mem_powerset]
          exact ⟨insert_subset hw hs, h01.trans (subset_insert _ _), hins⟩)
        rw [card_insert_of_notMem hwK] at this
        omega
    have hsum := degsum G lay hlay K1 j (K1 ∩ L (j + 1)).card (K1.card - 1) (K1.card - 1)
      (K1 ∩ L (j + 2)).card hmem
      (by
        intro w hw
        refine card_le_card fun v hv => ?_
        rw [mem_filter] at hv
        have h1 := hlay v w hv.2
        rw [mem_inter, memL]
        refine ⟨hv.1, ?_⟩
        rcases hmem v hv.1 with h | h <;> omega)
      (fun w hw => hin w (mem_union_left _ ((memL _ _).2 hw)))
      (fun w hw => hin w (mem_union_right _ ((memL _ _).2 hw)))
      (by
        intro w hw
        refine card_le_card fun v hv => ?_
        rw [mem_filter] at hv
        have h1 := hlay w v hv.2.symm
        rw [mem_inter, memL]
        refine ⟨hv.1, ?_⟩
        rcases hmem v hv.1 with h | h <;> omega)
    have hlow : K1.card * d ≤ ∑ v ∈ K1, G.degree v := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun v _ => hd v
    have := hlow.trans hsum
    change _ ≤ _ * (L j).card + _ * (L (j + 1)).card + _ * (L (j + 2)).card
      + _ * (L (j + 3)).card at this
    rw [Nat.mul_add]
    omega
  have hdisj : ∀ j, Disjoint (L (j + 1)) (L (j + 2)) := by
    intro j
    rw [disjoint_left]
    intro v h1 h2
    rw [memL] at h1 h2; omega
  have hsplit : ∀ j (K1 : Finset V), K1 ⊆ L (j + 1) ∪ L (j + 2) →
      (K1 ∩ L (j + 1)).card + (K1 ∩ L (j + 2)).card = K1.card := by
    intro j K1 h
    rw [← card_union_of_disjoint ((hdisj j).mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, inter_eq_left.2 h]
  refine ⟨fun i => (L i).card, fun i => (K i).card, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : G.neighborFinset x ⊆ L 1 := by
      intro v hv
      exact (memL 1 v).mpr (SimpleGraph.dist_eq_one_iff_adj.mpr (G.mem_neighborFinset x v |>.mp hv))
    exact (hd x).trans (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_le_card hsub)
  · rw [← card_biUnion]
    · exact card_le_univ _
    · intro a _ b _ hab
      change Disjoint (L a) (L b)
      rw [disjoint_left]
      intro v h1 h2
      rw [memL] at h1 h2
      exact hab (h1.symm.trans h2)
  · intro i hi
    refine ⟨?_, hle _ (hKc i), card_le_card (hKL i)⟩
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    have hdi : lay (p.getVert i) = i := by
      have h1 : lay (p.getVert i) ≤ i := by
        have := SimpleGraph.dist_le (p.take i)
        rw [SimpleGraph.Walk.take_length] at this
        exact this.trans (min_le_left _ _)
      have h2 : G.dist (p.getVert i) y ≤ p.length - i := by
        have := SimpleGraph.dist_le (p.drop i)
        rwa [SimpleGraph.Walk.drop_length] at this
      have h3 := hc.dist_triangle (u := x) (v := p.getVert i) (w := y)
      have h4 : lay (p.getVert i) = G.dist x (p.getVert i) := rfl
      omega
    have := hKm i {p.getVert i} (by rw [singleton_subset_iff, memL]; exact hdi) (by simp)
    simpa using this
  · intro j
    show condS d (L j).card (L (j + 1)).card (L (j + 2)).card (K (j + 1)).card
    have hsum := degsum G lay hlay (K (j + 1)) j (K (j + 1)).card ((K (j + 1)).card - 1)
      (K (j + 1)).card 0 (fun v hv => Or.inl ((memL _ _).1 (hKL _ hv)))
      (fun w _ => card_filter_le _ _)
      (by
        intro w hw
        by_cases hwK : w ∈ K (j + 1)
        · rw [← card_erase_of_mem hwK]
          refine card_le_card fun v hv => ?_
          rw [mem_filter] at hv
          exact mem_erase.2 ⟨hv.2.ne, hv.1⟩
        · by_contra hcon
          have hall : (K (j + 1)).filter (fun v => G.Adj v w) = K (j + 1) := by
            refine eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          have hins : G.IsClique ((insert w (K (j + 1)) : Finset V) : Set V) := by
            rw [coe_insert, SimpleGraph.isClique_insert]
            refine ⟨hKc _, fun v hv _ => ?_⟩
            have : v ∈ (K (j + 1)).filter (fun v => G.Adj v w) := by
              rw [hall]; exact mem_coe.1 hv
            exact (mem_filter.1 this).2.symm
          have := hKm (j + 1) _ (insert_subset ((memL _ _).2 hw) (hKL _)) hins
          rw [card_insert_of_notMem hwK] at this
          omega)
      (fun w _ => card_filter_le _ _)
      (by
        intro w hw
        rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro v hv hvw
        have h1 := hlay w v hvw.symm
        have h2 := (memL _ _).1 (hKL _ hv)
        omega)
    have hlow : (K (j + 1)).card * d ≤ ∑ v ∈ K (j + 1), G.degree v := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun v _ => hd v
    have := hlow.trans hsum
    change _ ≤ _ * (L j).card + _ * (L (j + 1)).card + _ * (L (j + 2)).card
      + _ * (L (j + 3)).card at this
    unfold condS
    rw [Nat.mul_add]
    omega
  · intro j
    show condP k d (L j).card (L (j + 1)).card (L (j + 2)).card (L (j + 3)).card
      (K (j + 1)).card (K (j + 2)).card
    constructor
    · obtain ⟨K1, h1, h2, h3, h4⟩ := hext j (K (j + 1)) ((hKL _).trans subset_union_left) (hKc _)
      have e1 : (K1 ∩ L (j + 1)).card = (K (j + 1)).card := by
        refine le_antisymm (hKm _ _ inter_subset_right (h3.subset (by
          exact_mod_cast inter_subset_left))) (card_le_card (subset_inter h1 (hKL _)))
      have e2 := hsplit j K1 h2
      have e3 := hle K1 h3
      have e4 := hKm (j + 2) (K1 ∩ L (j + 2)) inter_subset_right (h3.subset (by
          exact_mod_cast inter_subset_left))
      refine ⟨(K1 ∩ L (j + 2)).card, mem_range.2 (by omega), e4, by omega, ?_⟩
      rw [← e1, e2]
      exact h4
    · obtain ⟨K1, h1, h2, h3, h4⟩ := hext j (K (j + 2)) ((hKL _).trans subset_union_right) (hKc _)
      have e1 : (K1 ∩ L (j + 2)).card = (K (j + 2)).card := by
        refine le_antisymm (hKm _ _ inter_subset_right (h3.subset (by
          exact_mod_cast inter_subset_left))) (card_le_card (subset_inter h1 (hKL _)))
      have e2 := hsplit j K1 h2
      have e3 := hle K1 h3
      have e4 := hKm (j + 1) (K1 ∩ L (j + 1)) inter_subset_right (h3.subset (by
          exact_mod_cast inter_subset_left))
      refine ⟨(K1 ∩ L (j + 1)).card, mem_range.2 (by omega), e4, by omega, ?_⟩
      rw [← e1, e2]
      exact h4

open Classical in
theorem exists_layers {k d : ℕ} (hc : G.Connected) (hcl : G.CliqueFree (k + 1))
    (hd : ∀ v, d ≤ G.degree v) : ∃ n s : ℕ → ℕ,
      (∑ i ∈ range (G.diam + 1), n i ≤ Fintype.card V) ∧
      (∀ i ≤ G.diam, 1 ≤ s i ∧ s i ≤ k ∧ s i ≤ n i) ∧
      (∀ j, condS d (n j) (n (j + 1)) (n (j + 2)) (s (j + 1))) ∧
      (∀ j, condP k d (n j) (n (j + 1)) (n (j + 2)) (n (j + 3)) (s (j + 1)) (s (j + 2))) := by
  obtain ⟨n, s, _, rest⟩ := exists_layers_first G hc hcl hd
  exact ⟨n, s, rest⟩

end graph

/-! ## Potentials -/

/-- least size of the next layer allowed by (S) -/
def lo (d b c s : ℕ) : ℕ := max 1 (d + (c + s - 1) / s - (b + c))

/-- first excess `x < X` for which the next size `lo + x` passes (S) and (P), else `X` -/
def xn (k d X b c e s v : ℕ) : ℕ :=
  ((List.range X).find? (fun x => decide (condS d c e (lo d c e v + x) v ∧
    condP k d b c e (lo d c e v + x) s v))).getD X

theorem lo_le {d b c e s : ℕ} (hs : 0 < s) (he : 0 < e) (h : condS d b c e s) :
    lo d b c s ≤ e := by
  unfold lo condS at *
  refine max_le he ?_
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have h1 : (c + (u + 1) - 1) / (u + 1) * (u + 1) ≤ c + (u + 1) - 1 := Nat.div_mul_le_self _ _
  by_contra hcon
  have h2 : b + e + c + 1 ≤ d + (c + (u + 1) - 1) / (u + 1) := by omega
  have h3 := Nat.mul_le_mul_left (u + 1) h2
  nlinarith [show c + (u + 1) - 1 = c + u by omega]

theorem xn_le {k d X b c e s v f : ℕ} (hf : 0 < f) (hv : 0 < v) (h1 : condS d c e f v)
    (h2 : condP k d b c e f s v) : lo d c e v + xn k d X b c e s v ≤ f := by
  have h0 := lo_le hv hf h1
  by_contra hcon
  have hx : f - lo d c e v < xn k d X b c e s v := by omega
  unfold xn at hx
  rcases hfd : (List.range X).find? (fun x => decide (condS d c e (lo d c e v + x) v ∧
    condP k d b c e (lo d c e v + x) s v)) with _ | x
  · rw [hfd, Option.getD_none] at hx
    rw [List.find?_eq_none] at hfd
    have := hfd (f - lo d c e v) (List.mem_range.2 hx)
    rw [show lo d c e v + (f - lo d c e v) = f by omega] at this
    exact this (by simpa using ⟨h1, h2⟩)
  · rw [hfd, Option.getD_some] at hx
    rw [List.find?_range_eq_some] at hfd
    have := hfd.2.2 (f - lo d c e v) hx
    rw [show lo d c e v + (f - lo d c e v) = f by omega] at this
    simp [h1, h2] at this

/-- the inequality of a potential for one transition -/
def StepOK (k d p X : ℕ) (φ : ℕ → ℕ → ℕ → ℕ → ℕ) (b c e s v : ℕ) : Prop :=
  s ≤ c → v ≤ e → ∀ x < X + 1, lo d (b + 1) (c + 1) (s + 1) + x ≤ e + 1 →
      φ (c + 1) (e + 1) (v + 1) (xn k d X (b + 1) (c + 1) (e + 1) (s + 1) (v + 1)) + p
        ≤ φ (b + 1) (c + 1) (s + 1) x + 2 * (e + 1)

instance (k d p X : ℕ) (φ : ℕ → ℕ → ℕ → ℕ → ℕ) (b c e s v : ℕ) :
    Decidable (StepOK k d p X φ b c e s v) := by unfold StepOK; infer_instance

/-- a valid potential (shifted by `2p-4`) for sizes at most `m` -/
def Pot (k d p m X : ℕ) (φ : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ b < m, ∀ c < m, ∀ s < k, ∀ x < X + 1,
    φ (b + 1) (c + 1) (s + 1) x + 4 ≤ 2 * p ∧ φ (b + 1) (c + 1) (s + 1) x ≤ 2 * (b + c)) ∧
  (∀ b < m, ∀ c < m, ∀ e < m, ∀ s < k, ∀ v < k, StepOK k d p X φ b c e s v)

theorem xn_lt (k d X b c e s v : ℕ) : xn k d X b c e s v < X + 1 := by
  unfold xn
  rcases h : (List.range X).find? (fun x => decide (condS d c e (lo d c e v + x) v ∧
    condP k d b c e (lo d c e v + x) s v)) with _ | x
  · simp
  · have := List.mem_of_find?_eq_some h
    rw [List.mem_range] at this
    simp; omega

theorem seq_bound {k d p m X : ℕ} {φ : ℕ → ℕ → ℕ → ℕ → ℕ} (hφ : Pot k d p m X φ) (hp : 2 ≤ p)
    (hm : 3 * p ≤ 2 * m + 6) (n s : ℕ → ℕ) (D : ℕ)
    (h1 : ∀ i ≤ D, 1 ≤ s i ∧ s i ≤ k ∧ s i ≤ n i)
    (hS : ∀ j, condS d (n j) (n (j + 1)) (n (j + 2)) (s (j + 1)))
    (hP : ∀ j, condP k d (n j) (n (j + 1)) (n (j + 2)) (n (j + 3)) (s (j + 1)) (s (j + 2))) :
    p * (D + 1) + 4 ≤ 2 * (∑ i ∈ range (D + 1), n i) + 2 * p := by
  -- invariant
  let T : ℕ → ℤ := fun i => 2 * ((∑ i ∈ range (i + 1), n i : ℕ) : ℤ) - p * (i + 1)
  have hT : ∀ i, T (i + 1) = T i + 2 * n (i + 1) - p := by
    intro i
    simp only [T]
    rw [sum_range_succ _ (i + 1)]
    push_cast; ring
  have key : ∀ i ≤ D, 4 - 2 * (p : ℤ) ≤ T i ∧ (m < n i → 0 ≤ T i) ∧
      (n i ≤ m → 2 * (n i : ℤ) - p ≤ T i ∨ (1 ≤ i ∧ n (i - 1) ≤ m ∧ ∃ x < X + 1,
        lo d (n (i - 1)) (n i) (s i) + x ≤ max 1 (n (i + 1)) ∧
        (φ (n (i - 1)) (n i) (s i) x : ℤ) + 4 - 2 * p ≤ T i)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := h1 0 hi
      have e : T 0 = 2 * (n 0 : ℤ) - p := by simp [T]
      rw [e]
      refine ⟨by omega, fun h => by omega, fun _ => Or.inl le_rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2, a3⟩ := ih (by omega)
      have hn1 := h1 (i + 1) hi
      have hn0 := h1 i (by omega)
      rw [hT]
      by_cases hb : m < n (i + 1)
      · refine ⟨by omega, fun _ => by omega, fun h => by omega⟩
      · by_cases hb0 : m < n i
        · have := a2 hb0
          refine ⟨by omega, fun h => by omega, fun _ => Or.inl (by omega)⟩
        · push Not at hb hb0
          have hstate : ∃ x < X + 1, lo d (n i) (n (i + 1)) (s (i + 1)) + x ≤ max 1 (n (i + 2)) ∧
              (φ (n i) (n (i + 1)) (s (i + 1)) x : ℤ) + 4 - 2 * p ≤ T i + 2 * n (i + 1) - p := by
            have hrange : ∀ x < X + 1, φ (n i) (n (i + 1)) (s (i + 1)) x + 4 ≤ 2 * p ∧
                φ (n i) (n (i + 1)) (s (i + 1)) x + 4 ≤ 2 * (n i + n (i + 1)) := by
              intro x hx
              have := hφ.1 (n i - 1) (by omega) (n (i + 1) - 1) (by omega) (s (i + 1) - 1)
                (by omega) x hx
              rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
                Nat.sub_add_cancel (by omega)] at this
              omega
            have hlo : lo d (n i) (n (i + 1)) (s (i + 1)) ≤ max 1 (n (i + 2)) := by
              rcases Nat.eq_zero_or_pos (n (i + 2)) with h0 | h0
              · have hs := hS i
                have : condS d (n i) (n (i + 1)) 1 (s (i + 1)) := by
                  unfold condS at hs ⊢
                  rw [h0] at hs
                  exact hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
                rw [h0]; exact lo_le hn1.1 Nat.one_pos this
              · exact (lo_le hn1.1 h0 (hS i)).trans (le_max_right _ _)
            rcases a3 hb0 with h | ⟨hi1, hm1, x, hx, hlx, hTx⟩
            · refine ⟨0, by omega, by simpa using hlo, ?_⟩
              have := hrange 0 (by omega)
              omega
            · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
              rw [Nat.add_sub_cancel] at hm1 hlx hTx
              have hnm := h1 j (by omega)
              refine ⟨xn k d X (n j) (n (j + 1)) (n (j + 2)) (s (j + 1)) (s (j + 2)),
                xn_lt _ _ _ _ _ _ _ _, ?_, ?_⟩
              · rcases Nat.eq_zero_or_pos (n (j + 3)) with h0 | h0
                · have hs := hS (j + 1)
                  have hpp := hP j
                  have c1 : condS d (n (j + 1)) (n (j + 2)) 1 (s (j + 2)) := by
                    unfold condS at hs ⊢
                    rw [show j + 1 + 2 = j + 3 by ring, h0] at hs
                    exact hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
                  have c2 : condP k d (n j) (n (j + 1)) (n (j + 2)) 1 (s (j + 1)) (s (j + 2)) := by
                    unfold condP at hpp ⊢
                    rw [h0] at hpp
                    obtain ⟨⟨y, y1, y2, y3, y4⟩, ⟨z, z1, z2, z3, z4⟩⟩ := hpp
                    exact ⟨⟨y, y1, y2, y3, y4.trans (Nat.add_le_add_left
                      (Nat.mul_le_mul_left _ (by omega)) _)⟩, ⟨z, z1, z2, z3, z4.trans
                      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)⟩⟩
                  rw [show j + 1 + 2 = j + 3 by ring, h0]
                  exact xn_le Nat.one_pos hn1.1 c1 c2
                · exact (xn_le h0 hn1.1 (hS (j + 1)) (hP j)).trans (le_max_right _ _)
              · have hstep := hφ.2 (n j - 1) (by omega) (n (j + 1) - 1) (by omega)
                  (n (j + 2) - 1) (by have := hn1; show n (j + 1 + 1) - 1 < m; omega)
                  (s (j + 1) - 1) (by omega) (s (j + 2) - 1)
                  (by have := hn1; show s (j + 1 + 1) - 1 < k; omega) (by omega)
                  (by have := hn1; show s (j + 1 + 1) - 1 ≤ n (j + 1 + 1) - 1; omega) x hx
                have p1 : 1 ≤ n (j + 2) := le_trans hn1.1 hn1.2.2
                have p2 : 1 ≤ s (j + 2) := hn1.1
                rw [Nat.sub_add_cancel (show 1 ≤ n j by omega),
                  Nat.sub_add_cancel (show 1 ≤ n (j + 1) by omega), Nat.sub_add_cancel p1,
                  Nat.sub_add_cancel hn0.1, Nat.sub_add_cancel p2] at hstep
                have hlx' : lo d (n j) (n (j + 1)) (s (j + 1)) + x ≤ n (j + 2) := by
                  rwa [show j + 1 + 1 = j + 2 by ring, max_eq_right p1] at hlx
                have := hstep hlx'
                change (φ (n (j + 1)) (n (j + 2)) (s (j + 2)) _ : ℤ) + 4 - 2 * p
                  ≤ T (j + 1) + 2 * n (j + 2) - p
                omega
          obtain ⟨x, hx, hlx, hTx⟩ := hstate
          refine ⟨by omega, fun h => by omega, fun _ => Or.inr ⟨by omega, ?_, x, hx, ?_, ?_⟩⟩
          · rwa [Nat.add_sub_cancel]
          · rwa [Nat.add_sub_cancel]
          · rwa [Nat.add_sub_cancel]
  have := (key D le_rfl).1
  simp only [T] at this
  have h2 : (p * (D + 1) + 4 : ℤ) ≤ 2 * ((∑ i ∈ range (D + 1), n i : ℕ) : ℤ) + 2 * p := by
    linarith
  exact_mod_cast h2

/-- The bound with the explicit additive constant one. -/
def SharpAt (r d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
    H.Connected → H.CliqueFree (2 * r) → H.minDegree = d →
      (H.diam : ℝ) ≤ 2 * (r - 1) * (3 * r + 2) / (2 * r ^ 2 - 1) * (Fintype.card V / d) + 1

theorem SharpAt.conj {r d : ℕ} (h : SharpAt r d) : EvenConjAt r d := ⟨1, h⟩

/-- Common algebraic step for both kinds of finite certificates. -/
theorem sharp_of_seq (r t : ℕ) (hr : 2 ≤ r) (ht : 0 < t)
    (bound : let k := 2*r-1
             let d := t * ((r-1)*(3*r+2))
             let p := t * (2*r^2-1)
             ∀ (n s : ℕ → ℕ) (D : ℕ), 2 ≤ p → d ≤ n 1 →
               (∀ i ≤ D, 1 ≤ s i ∧ s i ≤ k ∧ s i ≤ n i) →
               (∀ j, condS d (n j) (n (j+1)) (n (j+2)) (s (j+1))) →
               (∀ j, condP k d (n j) (n (j+1)) (n (j+2)) (n (j+3)) (s (j+1)) (s (j+2))) →
               p * (D+1) + 4 ≤ 2 * (∑ i ∈ range (D+1), n i) + 2*p) :
    SharpAt r (t * ((r-1)*(3*r+2))) := by
  intro V _ H _ hc hcl hmin
  have hr2 : 1 ≤ 2 * r ^ 2 := by nlinarith
  have hcl' : H.CliqueFree (2 * r - 1 + 1) := by
    rwa [show 2 * r - 1 + 1 = 2 * r by omega]
  obtain ⟨n, s, hfirst, h0, h1, hS, hP⟩ := exists_layers_first H hc hcl'
    (fun v => hmin ▸ H.minDegree_le_degree v)
  have hp2 : 2 ≤ t * (2 * r ^ 2 - 1) := by
    have : 2 ≤ 2 * r ^ 2 - 1 := by
      have : 4 ≤ r ^ 2 := by nlinarith
      omega
    exact this.trans (Nat.le_mul_of_pos_left _ ht)
  have hb := bound n s H.diam hp2 hfirst h1 hS hP
  have hb2 : t * (2 * r ^ 2 - 1) * (H.diam + 1) + 4 ≤
      2 * Fintype.card V + 2 * (t * (2 * r ^ 2 - 1)) := by omega
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hM : (0 : ℝ) < 2 * (r : ℝ) ^ 2 - 1 := by nlinarith
  have hb3 : (t : ℝ) * (2 * r ^ 2 - 1) * (H.diam + 1) + 4 ≤
      2 * Fintype.card V + 2 * (t * (2 * r ^ 2 - 1)) := by
    have : ((t * (2 * r ^ 2 - 1) * (H.diam + 1) + 4 : ℕ) : ℝ) ≤
      ((2 * Fintype.card V + 2 * (t * (2 * r ^ 2 - 1)) : ℕ) : ℝ) := by exact_mod_cast hb2
    push_cast [Nat.cast_sub hr2] at this
    linarith
  have hr1 : (r : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have e1 : 2 * ((r : ℝ) - 1) * (3 * r + 2) / (2 * r ^ 2 - 1) *
      (Fintype.card V / ((t * ((r - 1) * (3 * r + 2)) : ℕ) : ℝ))
      = 2 * Fintype.card V / (t * (2 * r ^ 2 - 1)) := by
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
    field_simp
  rw [e1, ← sub_le_iff_le_add, le_div_iff₀ (mul_pos ht' hM)]
  nlinarith

/-- A valid potential proves the conjectured bound, with additive constant `1`. -/
theorem sharp_of_pot (r t m X : ℕ) (hr : 2 ≤ r) (ht : 0 < t) (φ : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hm : 3 * (t * (2 * r ^ 2 - 1)) ≤ 2 * m + 6)
    (hφ : Pot (2 * r - 1) (t * ((r - 1) * (3 * r + 2))) (t * (2 * r ^ 2 - 1)) m X φ) :
    SharpAt r (t * ((r - 1) * (3 * r + 2))) := by
  apply sharp_of_seq r t hr ht
  intro k d p n s D hp2 _ h1 hS hP
  exact seq_bound hφ hp2 hm n s D h1 hS hP

/-- A valid potential proves the conjectured bound, with additive constant `1`. -/
theorem even_of_pot (r t m X : ℕ) (hr : 2 ≤ r) (ht : 0 < t) (φ : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hm : 3 * (t * (2 * r ^ 2 - 1)) ≤ 2 * m + 6)
    (hφ : Pot (2 * r - 1) (t * ((r - 1) * (3 * r + 2))) (t * (2 * r ^ 2 - 1)) m X φ) :
    EvenConjAt r (t * ((r - 1) * (3 * r + 2))) := by
  exact (sharp_of_pot r t m X hr ht φ hm hφ).conj

/-! ## The case `r = 2`, `d = 8` -/

/-- the potential, stored in base 16 -/
def tab : ℕ := 0xaaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaa9aaaaaa9aaaaaa900000000000000aaaaaa7aaaaaa70000000000000000000005aaaaa500000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaa8aaaaaa8aaaaaa8000000000000007aaaaa77aaaaa7000000000000000000000aaaaa5500000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaa8aaaaaa8aaaaaa800000008aaaa8a8aaaaa88aaaaa800000000000000aaaaa77aaaaa77000000000000000000000aaaaa5500000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa00000008aaaa8a8aaaa898aaaaa800000009aaaa7a9aaaa789aaaaa7000000000000007aaa6677aaaaa60000000000000000000005aaaaa500000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa00000009aaaa9a9aaaa9a9aaaaa900000007aaaa8a7aaaa887aaaaa800000009aaa8aa9aaaa889aaaaa8000000000000007aaaa677aaaaa6000000000000000000000888885500000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa00000009aaaa9a9aaaa9a9aaaaa900000007aa7a9a7aaa7a97aaaaa700000007aaa78a7aaa7887aaaaa700000009aaa7aa9aaaa779aaaaa70000000000000088888558888885000000000000000000000666666300000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa00000009aa9a9a9aaa9a99aaaaa900000007aaa89a7aaaa897aaaaa800000007aaaa7a7aaaa787aaaaa700000007888868788888678888860000000000000066666546666664000000000000000000000444444300000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaaaaaaaaaaaaaaaaaa0000000aaaa99aaaaaa99aaaaaa90000000aa7a88aaaa7a88aaaaaa70000000aaa6a7aaaaa6a7aaaaaa6000000088885868888586888888500000006666456666664566666640000000000000044444434444443000000000000000000000222222200000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaa0000000aaaaa9aaaaaaa9aaaaaa90000000aaaaa79aaaaaa7aaaaaa70000000aaaaa7aaaaaaa7aaaaaa700000008888866888888688888860000000666666466666646666664000000044444444444444444444400000000000000222222222222220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def phi2 (b c s x : ℕ) : ℕ := tab / 16 ^ (((b * 10 + c) * 4 + s) * 7 + x) % 16

theorem pot2 : Pot 3 8 7 9 6 phi2 := by
  unfold Pot
  constructor <;> decide +kernel

/-- **`K₄`-free graphs, minimum degree 8**: the conjectured bound holds. -/
theorem even_two_eight : EvenConjAt 2 8 :=
  even_of_pot 2 1 9 6 (by norm_num) (by norm_num) phi2 (by norm_num) pot2

end E612

#print axioms E612.erdos612_even_false_all
#print axioms E612.erdos612_even_false_large
#print axioms E612.even_of_pot
#print axioms E612.even_two_eight
