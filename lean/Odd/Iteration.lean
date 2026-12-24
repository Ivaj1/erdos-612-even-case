import Odd.Core

/-! Bounded relaxation of difference constraints. A strict update increases
the total potential. A feasible assignment bounds that total throughout,
so a finite iteration removes the enumeration over potential functions. -/
namespace E612.Odd
open Finset

namespace Relax
variable {A : Type} [Fintype A] (edge : A → A → Prop) [DecidableRel edge]
  (cost : A → ℕ) (p B : ℕ)

def raise (f : A → ℕ) (y : A) : ℕ :=
  max (f y) (univ.sup fun x => if edge x y then f x + p - cost x else 0)

def iter : ℕ → A → ℕ
  | 0 => fun _ => 0
  | i+1 => raise edge cost p (iter i)

def valid (f : A → ℕ) : Prop :=
  (∀ x, f x ≤ B) ∧ (∀ x y, edge x y → f x + p ≤ cost x + f y)

instance (f : A → ℕ) : Decidable (valid edge cost p B f) := by
  unfold valid; infer_instance

def steps (A : Type) [Fintype A] (B : ℕ) := Fintype.card A * B + 1

def accepts : Bool := decide (∀ x, iter edge cost p (steps A B) x ≤ B)

theorem upward (i : ℕ) (x : A) :
    iter edge cost p i x ≤ iter edge cost p (i+1) x := by
  rw [iter,raise]
  exact le_max_left _ _

theorem upper {f : A → ℕ} (hf : valid edge cost p B f) (i : ℕ) :
    ∀ x, iter edge cost p i x ≤ f x := by
  induction i with
  | zero => intro x; exact Nat.zero_le _
  | succ i ih =>
    intro y
    rw [iter,raise]
    refine max_le (ih y) (Finset.sup_le ?_)
    intro x _
    split
    · rename_i h
      have := hf.2 x y h
      have := ih x
      omega
    · exact Nat.zero_le _

theorem stable {i : ℕ} (h : iter edge cost p i = iter edge cost p (i+1)) :
    ∀ x y, edge x y → iter edge cost p i x + p ≤ cost x + iter edge cost p i y := by
  intro x y hxy
  have e : iter edge cost p i x + p - cost x ≤ iter edge cost p (i+1) y := by
    rw [iter,raise]
    apply le_max_of_le_right
    have h₁ := le_sup (s:=univ)
      (f:=fun z => if edge z y then iter edge cost p i z + p - cost z else 0) (mem_univ x)
    simpa only [ite_eq_left hxy] using h₁
  rw [← h] at e
  omega

theorem growth {n : ℕ}
    (moves : ∀ i < n, iter edge cost p i ≠ iter edge cost p (i+1)) :
    n ≤ ∑ x, iter edge cost p n x := by
  classical
  induction n with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h₁ := ih (fun i hi => moves i (by omega))
    have h₂ : ∃ x, iter edge cost p j x < iter edge cost p (j+1) x := by
      by_contra! h
      apply moves j (by omega)
      exact funext fun x => le_antisymm (upward edge cost p j x) (h x)
    have h₃ : (∑ x, iter edge cost p j x) < ∑ x, iter edge cost p (j+1) x := by
      obtain ⟨x,hx⟩ := h₂
      exact sum_lt_sum (fun y _ => upward edge cost p j y) ⟨x, mem_univ _, hx⟩
    omega

theorem correct :
    accepts edge cost p B = true ↔
      ∃ f : A → Fin (B+1), ∀ x y, edge x y → (f x).val + p ≤ cost x + (f y).val := by
  rw [accepts,decide_eq_true_eq]
  constructor
  · intro bound
    let N := steps A B
    have found : ∃ i < N, iter edge cost p i = iter edge cost p (i+1) := by
      by_contra! h
      have lo := growth edge cost p h
      have hi : (∑ x, iter edge cost p N x) ≤ ∑ _x : A, B :=
        sum_le_sum (fun x _ => bound x)
      rw [sum_const,card_univ,smul_eq_mul] at hi
      unfold N steps at *
      omega
    obtain ⟨i,hi,e⟩ := found
    have mon : Monotone (iter edge cost p) := monotone_nat_of_le_succ (upward edge cost p)
    refine ⟨fun x => ⟨iter edge cost p i x, Nat.lt_succ_of_le ((mon hi.le x).trans (bound x))⟩,?_⟩
    exact stable edge cost p e
  · rintro ⟨f,hf⟩ x
    have hv : valid edge cost p B (fun x => (f x).val) :=
      ⟨fun x => Nat.le_of_lt_succ (f x).isLt,hf⟩
    exact (upper edge cost p B hv _ x).trans (hv.1 x)

/- Store all values after each round. In particular the evaluation of a
predecessor does not require a further recursive pass over the graph. -/
variable [DecidableEq A]

def read (table : Finset (A × ℕ)) (y : A) : ℕ :=
  table.sup fun e => if e.1 = y then e.2 else 0

def store (f : A → ℕ) := univ.image fun x => (x,f x)

theorem read_store (f : A → ℕ) : read (store f) = f := by
  ext y
  unfold read store
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    simp only
    split
    · subst x; exact le_rfl
    · exact Nat.zero_le _
  · have h : (y,f y) ∈ univ.image (fun x => (x,f x)) :=
      mem_image.mpr ⟨y,mem_univ _,rfl⟩
    have hh := le_sup (f:=fun e : A × ℕ => if e.1 = y then e.2 else 0) h
    simpa using hh

def run : ℕ → Finset (A × ℕ)
  | 0 => ∅
  | i+1 => store (raise edge cost p (read (run i)))

theorem read_run (i : ℕ) : read (run edge cost p i) = iter edge cost p i := by
  induction i with
  | zero =>
    funext x
    simp [run,read,iter]
  | succ i ih => rw [run,read_store,ih,iter]


/-- Stop early on overflow or as soon as the current assignment works.
The fuel bounds only the number of strict increases. -/
def search : ℕ → Finset (A × ℕ) → Bool
  | 0, tab => decide (∀ x, read tab x ≤ B)
  | i+1, tab =>
    if ∀ x, read tab x ≤ B then
      if ∀ x y, edge x y → read tab x + p ≤ cost x + read tab y then true
      else search i (store (raise edge cost p (read tab)))
    else false

theorem search_spec (fuel i : ℕ) :
    search edge cost p B fuel (run edge cost p i) = true ↔
      ∀ x, iter edge cost p (i + fuel) x ≤ B := by
  induction fuel generalizing i with
  | zero => simp only [search,decide_eq_true_eq,read_run,add_zero]
  | succ j ih =>
    rw [search]
    split
    · rename_i h
      split
      · rename_i works
        have hv : valid edge cost p B (read (run edge cost p i)) := ⟨h,works⟩
        exact iff_of_true rfl (fun x => (upper edge cost p B hv _ x).trans (h x))
      · rw [← run,ih,show i+1+j=i+(j+1) by omega]
    · rename_i h
      apply iff_of_false (by decide)
      intro h'
      apply h
      rw [read_run]
      have mon : Monotone (iter edge cost p) := monotone_nat_of_le_succ (upward edge cost p)
      exact fun x => le_trans (mon (show i ≤ i+(j+1) by omega) x) (h' x)

def evaluate : Bool := search edge cost p B (steps A B) ∅

theorem evaluate_iff : evaluate edge cost p B = true ↔
    ∃ f : A → Fin (B+1), ∀ x y, edge x y → (f x).val + p ≤ cost x + (f y).val := by
  rw [← correct,accepts,decide_eq_true_eq]
  simpa only [evaluate,run,zero_add] using search_spec edge cost p B (steps A B) 0

end Relax

def relax (r t : ℕ) : Bool :=
  let d := t*(3*r-1)
  let p := r*t
  Relax.evaluate (A:=State (width d p) d) (Step (2*r)) State.size p (budget d p)

theorem relax_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ relax r t = true := by
  rw [classification hr ht,classify,decide_eq_true_eq]
  unfold relax
  exact (Relax.evaluate_iff _ _ _ _).symm
end E612.Odd
