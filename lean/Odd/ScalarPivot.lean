import Odd.PaletteTest
/-! For a cyclic word, replace every chosen cap by the *actual* excess.
Count the occupied colours of the centre and budget their missed vertices
simultaneously on both sides. -/
namespace E612.Odd.Scalar
open Palette Finset
variable {d k u p w : ℕ} {A B C : Letter d}

def width (k : ℕ) (B : Letter d) := mass k B

theorem occupied (hk : 0 < k) (h : Legal k A B C) : 0 < width k B := by
  have e : cell B 0 ≤ mass k B := single_le_sum (f:=cell B)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  exact lt_of_lt_of_le h.1 e

theorem local_sum (h : Legal k A B C) (hi : i < k) (b : 0 < cell B i) :
    d + cell A (k-1-i) + cell B i + cell C (k-1-i) ≤
      width k A + width k B + width k C := by
  have e := h.2 i hi b
  have hj : k-1-i < k := by omega
  have := rest_add (f:=cell A) hj
  have := rest_add (f:=cell B) hi
  have := rest_add (f:=cell C) hj
  unfold width mass
  unfold others at e
  omega

theorem positive (hk : 0 < k) (h : Legal k A B C) :
    d < width k A + width k B + width k C := by
  have e := local_sum h hk h.1
  have := h.1
  omega

theorem below (h : Legal k A B C)
    (eq : width k A + width k B + width k C = d+u) (i) (hi : i < k) : cell B i ≤ u := by
  by_cases b : 0 < cell B i
  · have := local_sum h hi b; omega
  omega

theorem budget {b l : ℕ → ℕ} (bound : ∀ i < k, l i ≤ p)
    (paid : ∀ i < k, 0 < b i → b i + l i ≤ u) :
    let m := ((range k).filter (fun i => 0 < b i)).card
    (∑ i ∈ range k, b i) + (∑ i ∈ range k, l i) ≤ m*u+(k-m)*p := by
  let s := (range k).filter (fun i => 0 < b i)
  have sub : s ⊆ range k := filter_subset _ _
  have hs : ∑ i ∈ s, (b i+l i) ≤ s.card*u := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s:=s) (g:=fun _ => u) fun i hi =>
        paid i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2)
  have ht : ∑ i ∈ range k \ s, (b i+l i) ≤ (k-s.card)*p := by
    suffices ∑ i ∈ range k \ s, (b i+l i) ≤ ∑ _ ∈ range k \ s, p by
      simpa [card_sdiff_of_subset sub] using this
    apply sum_le_sum
    intro i hi
    obtain ⟨z,out⟩ := mem_sdiff.mp hi
    have := bound i (mem_range.mp z)
    have : ¬0 < b i := fun h => out (mem_filter.mpr ⟨z,h⟩)
    omega
  rw [← sum_add_distrib,← sum_sdiff sub,add_comm]
  exact Nat.add_le_add hs ht

theorem pivot (h : Legal k A B C) (eq : width k A + width k B + width k C = d+u)
    (left : ∀ i < k, cell A i ≤ p) (right : ∀ i < k, cell C i ≤ w) :
    Pivot k (width k A) (width k B) (width k C) p u w := by
  let f (i : ℕ) := cell A (k-1-i)
  let g (i : ℕ) := cell C (k-1-i)
  have a (i : ℕ) (hi : i < k) : f i ≤ p := left _ (by omega)
  have c (i : ℕ) (hi : i < k) : g i ≤ w := right _ (by omega)
  have all (i : ℕ) (hi : i < k) (occ : 0 < cell B i) :
      cell B i + (f i+g i) ≤ u := by
    have := local_sum h hi occ
    unfold f g
    omega
  refine ⟨((range k).filter (fun i => 0 < cell B i)).card,
    (card_le_card (filter_subset _ _)).trans_eq (card_range _),?_,?_,?_,?_⟩
  · simpa [width,mass] using budget (b:=cell B) (p:=0) (u:=u) (k:=k)
      (l:=fun _ => 0) (fun _ _ => le_rfl) (fun i hi _ => by simpa using below h eq i hi)
  · have z := budget (b:=cell B) (u:=u) a (fun i hi v => by have := all i hi v; omega)
    simpa only [f,sum_range_reflect,width,mass] using z
  · have z := budget (b:=cell B) (u:=u) c (fun i hi v => by have := all i hi v; omega)
    simpa only [g,sum_range_reflect,width,mass] using z
  · have z := budget (b:=cell B) (u:=u) (l:=fun i => f i+g i)
      (fun i hi => Nat.add_le_add (a i hi) (c i hi)) all
    simpa only [sum_add_distrib,f,g,sum_range_reflect,width,mass,add_assoc] using z

end E612.Odd.Scalar
