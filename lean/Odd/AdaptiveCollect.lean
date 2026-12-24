import Odd.AdaptiveCore

namespace E612.Odd.Adaptive

def Span (P : Nat → Nat) (i a b : Nat) :=
  ∀ m : Nat, a ≤ m → m < b → ∃ z, root P i (i+m/2) (m%2) z = true

theorem atIndex {f : Nat → Bool} {i n : Nat} (h : loop f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loop,Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

theorem part (P : Nat → Nat) (i a n : Nat) (f : Nat → Nat)
    (h : batch P i (i+a/2) (a%2) n f = true) : Span P i a (a+n) := by
  intro m h₁ h₂
  unfold batch at h
  have hh := atIndex h (show m-a < n by omega)
  refine ⟨f (m-a), ?_⟩
  rw [show i+m/2 = i+a/2+(a%2+(m-a))/2 by omega,
      show m%2 = (a%2+(m-a))%2 by omega]
  exact hh

variable {P : Nat → Nat} {i a b c : Nat}

theorem join (h : Span P i a b) (g : Span P i b c) : Span P i a c := by
  intro m lo hi
  by_cases hm : m < b
  · exact h m lo hm
  exact g m (by omega) hi

def Rows (P : Nat → Nat) (n : Nat) :=
  ∀ i < n, Span P i 0 (178-3*i)

theorem empty (P : Nat → Nat) : Rows P 0 := by intro i hi; omega
theorem append (h : Rows P i) (g : Span P i 0 (178-3*i)) : Rows P (i+1) := by
  intro j hj
  by_cases e : j = i
  · exact e.symm ▸ g
  exact h j (by omega)

end E612.Odd.Adaptive
