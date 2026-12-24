import Odd.Realize

/-! Closing a walk. Introduce d private vertices per boundary vertex,
then a common independent layer of size d. Bridges therefore cost at most
d + 2pd between small layers. All three new layers are independent. -/
namespace E612.Odd
open Finset
variable {W d k p : ℕ}

def blank (s : Finset (Fin W)) (b : Fin (d+1)) : State W d :=
  (s,fun _ _ => false,fun _ => b)

@[simp] theorem blank_size (s : Finset (Fin W)) (b : Fin (d+1)) : (blank s b).size = s.card := rfl

theorem blank_small {s t : Finset (Fin W)} {b : Fin (d+1)}
    (h : (blank s b).complete t) : t.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have v : false = true := (h.2 i hi j hj ne).2.1
  contradiction

def allEdges (W : ℕ) : Mat W := fun _ _ => true
theorem full_link {s t : Finset (Fin W)} {a b : Fin (d+1)}
    (hk : 2 ≤ k) (hs : 0 < s.card) (ht : 0 < t.card)
    (h₁ : d ≤ a.val + t.card) (h₂ : b.val ≤ s.card) :
    Link k (blank s a) (blank t b) (allEdges W) := by
  refine ⟨hs,ht,?_,?_,?_⟩
  · intro i _
    have h : (blank t b).outgoing (allEdges W) i = t := by
      simp [State.outgoing,State.cells,blank,allEdges]
    rw [h]
    change d ≤ a.val + _ + _
    omega
  · intro j _
    have h : (blank s a).incoming (allEdges W) j = s := by
      simp [State.incoming,State.cells,blank,allEdges]
    rw [h]; exact ⟨hs,h₂⟩
  · intro u v hu hv _
    have := blank_small hu
    have := blank_small hv
    omega

/-- A private bunch of d leaves for each member of s, with an owner map. -/
theorem private_cells (s : Finset (Fin W)) (hd : 0 < d) (hs : 0 < s.card) (hw : s.card*d ≤ W) :
    ∃ (z : Finset (Fin W)) (π : Fin W → Fin W), z.card = s.card*d ∧
      (∀ j ∈ z, π j ∈ s) ∧ ∀ i ∈ s, d ≤ (z.filter (fun j => π j = i)).card := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥s × Fin d) (β := Fin W)
    (by simpa using hw)
  letI : Nonempty (↥s × Fin d) := by
    obtain ⟨x,hx⟩ := card_pos.mp hs
    exact ⟨⟨⟨x,hx⟩,⟨0,hd⟩⟩⟩
  let π := fun j => ((Function.invFun f j).1).val
  have val : ∀ x, π (f x) = x.1.val := by
    intro x; unfold π; rw [Function.leftInverse_invFun f.injective x]
  refine ⟨univ.image f,π,by simp [card_image_of_injective _ f.injective],
    fun j _ => (Function.invFun f j).1.property,?_⟩
  intro i hi
  let g := fun v : Fin d => f (⟨i,hi⟩,v)
  have inj : Function.Injective g := by intro a b e; exact (Prod.mk.inj (f.injective e)).2
  have sub : univ.image g ⊆ (univ.image f).filter (fun j => π j = i) := by
    intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),val _⟩
  simpa [card_image_of_injective _ inj] using card_le_card sub

def hub (s : Finset (Fin W)) (d : ℕ) := blank s (Fin.last d)

/-- Both directions of the connection to the hub. -/
theorem bridges (s : Finset (Fin W)) (a : State W d)
    (hk : 2 ≤ k) (hs : s.card = d) (hd : 0 < d) (ha : 0 < a.size)
    (hw : a.size*d ≤ W) (hfree : ∀ u, a.complete u → u.card ≤ k) :
    Path k (hub s d) a 2 (d+a.size*d) ∧ Path k a (hub s d) 2 (a.size+a.size*d) := by
  obtain ⟨z,π,hz,hπ,hb⟩ := private_cells a.cells hd ha hw
  change z.card = a.size*d at hz
  have hdz : d ≤ z.card := by rw [hz]; exact Nat.le_mul_of_pos_left _ ha
  let Y : Mat W := fun i j => decide (π i = j)
  let Z : Mat W := fun i j => Y j i
  have he : Link k (blank z (Fin.last d)) a Y := by
    refine ⟨by rw [blank_size]; omega,ha,?_,?_,?_⟩
    · intro i _
      change d ≤ d + _ + _
      omega
    · intro j hj
      have h : d ≤ ((blank z (Fin.last d)).incoming Y j).card := by
        simpa [State.incoming,State.cells,blank,Y] using hb j hj
      exact ⟨hd.trans_le h,(Nat.le_of_lt_succ (a.2.2 j).isLt).trans h⟩
    · intro u v hu hv hall
      rcases u.eq_empty_or_nonempty with e|⟨i,hi⟩
      · simpa [e] using hfree v hv
      · have hv' : v.card ≤ 1 := card_le_one.mpr (by
          intro x hx y hy
          have ex : π i = x := of_decide_eq_true (hall i hi x hx)
          have ey : π i = y := of_decide_eq_true (hall i hi y hy)
          exact ex.symm.trans ey)
        have := blank_small hu
        omega
  have he' : Link k a (blank z (0 : Fin (d+1))) Z := by
    refine ⟨ha,by rw [blank_size]; omega,?_,?_,?_⟩
    · intro i hi
      have h : d ≤ ((blank z (0 : Fin (d+1))).outgoing Z i).card := by
        simpa [State.outgoing,State.cells,blank,Z,Y] using hb i hi
      omega
    · intro j hj
      refine ⟨card_pos.mpr ⟨π j,mem_filter.mpr ⟨hπ j hj,?_⟩⟩,Nat.zero_le _⟩
      simp [Z,Y]
    · intro u v hu hv hall
      rcases v.eq_empty_or_nonempty with e|⟨j,hj⟩
      · simpa [e] using hfree u hu
      · have hu' : u.card ≤ 1 := card_le_one.mpr (by
          intro x hx y hy
          have ex : π j = x := of_decide_eq_true (hall x hx j hj)
          have ey : π j = y := of_decide_eq_true (hall y hy j hj)
          exact ex.symm.trans ey)
        have := blank_small hv
        omega
  have e₁ : Step k (hub s d) (blank z (Fin.last d)) :=
    ⟨_,full_link hk (by omega) (by omega) (by omega) (by simp [hs])⟩
  have e₂ : Step k (blank z (0 : Fin (d+1))) (hub s d) :=
    ⟨_,full_link hk (by omega) (by omega) (by simp [hs]) (by simpa using hdz)⟩
  constructor
  · have q := Path.cons e₁ (Path.one (show Step k _ _ from ⟨Y,he⟩))
    rwa [hub,blank_size,blank_size,hs,hz] at q
  · have q := Path.cons (show Step k _ _ from ⟨Z,he'⟩) (Path.one e₂)
    rwa [blank_size,hz] at q

end E612.Odd
