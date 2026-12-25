import Odd.Sufficiency

/-! A maximum clique in one layer constrains *both* neighbours at once.
This is the point needed for colours shared on two consecutive edges. -/
namespace E612.Odd.Palette
open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k p u w i j : ℕ} {A B C K : Finset V}

def missed (S : Finset V) (v : V) := S.filter fun y => ¬G.Adj v y
def cost (K S : Finset V) := ∑ v ∈ K, (missed G S v).card

def tight (S : Finset V) (u : ℕ) :=
  ∀ v ∈ S, (missed G S v).card ≤ u

def localBound (A B C : Finset V) (u : ℕ) :=
  ∀ v ∈ B, (missed G A v).card + (missed G B v).card + (missed G C v).card ≤ u

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem clique_le (hk : G.CliqueFree (k+1)) (h : G.IsClique (K : Set V)) :
    K.card ≤ k := by
  by_contra hcon
  obtain ⟨S,h₁,h₂⟩ := exists_subset_card_eq (show k+1 ≤ K.card by omega)
  exact hk S ⟨h.subset (by exact_mod_cast h₁),h₂⟩

theorem extend (hK : G.IsClique (K : Set V)) (A : Finset V) :
    ∃ L : Finset V, K ⊆ L ∧ L ⊆ K ∪ A ∧ G.IsClique (L : Set V) ∧ A.card ≤ cost G L A := by
  obtain ⟨L,hl,hmax⟩ := exists_max_image ((K ∪ A).powerset.filter
    (fun L => K ⊆ L ∧ G.IsClique (L : Set V))) card ⟨K,by
      simp only [mem_filter,mem_powerset]
      exact ⟨subset_union_left,Subset.rfl,hK⟩⟩
  rw [mem_filter,mem_powerset] at hl
  refine ⟨L,hl.2.1,hl.1,hl.2.2,?_⟩
  have cover : A ⊆ L.biUnion (missed G A) := by
    intro x hx
    by_contra bad
    have adj : ∀ v ∈ L, G.Adj v x := by
      intro v hv
      by_contra h
      exact bad (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hx,h⟩⟩)
    have out : x ∉ L := fun h => (adj x h).ne rfl
    have h₁ : G.IsClique (↑(insert x L) : Set V) := by
      intro a ha b hb ne
      simp only [mem_coe,mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · contradiction
      · exact (adj b hb).symm
      · exact adj a ha
      · exact hl.2.2 ha hb ne
    have h₂ := hmax (insert x L) (by
      rw [mem_filter,mem_powerset]
      exact ⟨insert_subset (mem_union_right _ hx) hl.1,
        hl.2.1.trans (subset_insert _ _),h₁⟩)
    rw [card_insert_of_notMem out] at h₂
    omega
  exact (card_le_card cover).trans card_biUnion_le

theorem neighbour (hk : G.CliqueFree (k+1)) (hK : G.IsClique (K : Set V))
    (ha : tight G A p) : A.card ≤ cost G K A + (k-K.card)*p := by
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := extend G hK A
  have h₅ := clique_le G hk h₃
  have bd : cost G (L \ K) A ≤ (k-K.card)*p := by
    have z := sum_le_sum (s:=L \ K) (fun v hv =>
      ha v (by
        have l := mem_sdiff.mp hv
        exact (mem_union.mp (h₂ l.1)).resolve_left l.2))
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset h₁] at z
    exact z.trans (Nat.mul_le_mul_right _ (by omega))
  unfold cost at *
  rw [← sum_sdiff h₁] at h₄
  omega

/-- The same clique is charged for the two neighbours. -/
theorem pivot (hk : G.CliqueFree (k+1)) (a : tight G A p) (c : tight G C w)
    (b : localBound G A B C u) :
    ∃ m ≤ k, B.card ≤ m*u ∧
      B.card+A.card ≤ m*u+(k-m)*p ∧ B.card+C.card ≤ m*u+(k-m)*w ∧
      B.card+A.card+C.card ≤ m*u+(k-m)*(p+w) := by
  obtain ⟨K,_,sub,cl,inside⟩ := extend G (K:=∅) (by simp) B
  rw [empty_union] at sub
  have left := neighbour G hk cl a
  have right := neighbour G hk cl c
  have all := sum_le_sum (s:=K) (fun v hv => b v (sub hv))
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at all
  refine ⟨K.card,clique_le G hk cl,?_⟩
  unfold cost at *
  rw [Nat.mul_add (k-K.card)]
  omega

end E612.Odd.Palette
