import Odd.PaletteExact
import Odd.Iteration

/-! In each triple, only the last full colour class and the possible
partial class have to be tested. All local sums have closed forms. -/
namespace E612.Odd.Palette
variable {k d i j r t : ℕ} {A B C : Letter d}

def sizeOfRow (k : ℕ) (B : Letter d) := min B.1.val (k*B.2.val)
def free (k : ℕ) (B : Letter d) (j : ℕ) := sizeOfRow k B - cell B j

theorem mass_eq (k : ℕ) (B : Letter d) : mass k B = sizeOfRow k B :=
  sum_part _ _ _

theorem free_eq (B : Letter d) (hj : j < k) : free k B j = others k B j := by
  have eq : others k B j + cell B j = mass k B := rest_add hj
  rw [free,← mass_eq,← eq,Nat.add_sub_cancel]

theorem free_up (B : Letter d) (h : i ≤ j) : free k B i ≤ free k B j := by
  have := Nat.mul_le_mul_right B.2.val h
  unfold free cell part
  omega

def last (k : ℕ) (B : Letter d) := min k (B.1.val / B.2.val)

def test (k : ℕ) (A B C : Letter d) (i : ℕ) : Prop :=
  i < k → 0 < cell B i → d ≤ free k A (k-1-i) + free k B i + free k C (k-1-i)
instance (k : ℕ) (A B C : Letter d) (i : ℕ) : Decidable (test k A B C i) := by
  unfold test; infer_instance

def check (k : ℕ) (A B C : Letter d) : Prop :=
  0 < cell B 0 ∧ test k A B C (last k B - 1) ∧ test k A B C (last k B)
instance (k : ℕ) (A B C : Letter d) : Decidable (check k A B C) := by
  unfold check; infer_instance

theorem full (hi : i < last k B) : cell B i = B.2.val := by
  have e : (i+1)*B.2.val ≤ B.1.val :=
    (Nat.mul_le_mul_right _ (le_trans hi (min_le_right _ _))).trans (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at e
  unfold cell part
  omega

theorem check_iff : check k A B C ↔ Legal k A B C := by
  have eq (j : ℕ) : test k A B C j ↔ (j < k → 0 < cell B j →
      d ≤ others k A (k-1-j) + others k B j + others k C (k-1-j)) := by
    unfold test
    apply forall_congr'
    intro hj
    rw [free_eq A (by omega),free_eq B hj,free_eq C (by omega)]
  refine ⟨fun ⟨h,e₁,e₂⟩ => ⟨h,?_⟩,fun h => ⟨h.1,(eq _).mpr (h.2 _),(eq _).mpr (h.2 _)⟩⟩
  intro i hi occ
  rw [← free_eq A (by omega),← free_eq B hi,← free_eq C (by omega)]
  have u : 0 < B.2.val := lt_of_lt_of_le occ (min_le_left _ _)
  have lim : i ≤ last k B := by
    refine le_min hi.le ((Nat.le_div_iff_mul_le u).mpr ?_)
    unfold cell part at occ
    omega
  rcases lim.eq_or_lt with e|e
  · subst i; exact e₂ hi occ
  have le : last k B ≤ k := min_le_left _ _
  have lt : last k B - 1 < last k B := by omega
  have fixed : free k B (last k B - 1) = free k B i := by rw [free,free,full lt,full e]
  have a := free_up (k:=k) A (show k-1-(last k B-1) ≤ k-1-i by omega)
  have c := free_up (k:=k) C (show k-1-(last k B-1) ≤ k-1-i by omega)
  specialize e₁ (by omega) (by rwa [full lt])
  omega

abbrev Node (d : ℕ) := Letter d × Letter d
def link (k : ℕ) (x y : Node d) : Prop := x.2 = y.1 ∧ check k x.1 x.2 y.2
instance (k : ℕ) : DecidableRel (@link d k) := by
  intro x y; unfold link; infer_instance

def decideAt (k d p : ℕ) :=
  Relax.evaluate (A:=Node d) (link k) (fun x => sizeOfRow k x.2) p (5*d+1)

theorem decide_iff {p : ℕ} : decideAt k d p = true ↔ Pass k d p := by
  rw [decideAt,Relax.evaluate_iff]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun A B => f (A,B),fun A B C e => ?_⟩
    rw [mass_eq]
    exact h (A,B) (B,C) ⟨rfl,check_iff.mpr e⟩
  · rintro ⟨f,h⟩
    refine ⟨fun x => f x.1 x.2,?_⟩
    rintro ⟨A,B⟩ ⟨B',C⟩ ⟨e,l⟩
    change B=B' at e
    subst B'
    rw [← mass_eq]
    exact h A B C (check_iff.mp l)

def evaluate (r t : ℕ) := decideAt (2*r) (t*(3*r-1)) (r*t)

theorem evaluate_iff (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ evaluate r t = true := by
  rw [evaluate,decide_iff,exact_iff hr ht]

theorem vertices (d : ℕ) : Fintype.card (Node d) = ((2*d+1)*(d+1))^2 := by
  simp [Node,Letter,pow_two]

end E612.Odd.Palette
