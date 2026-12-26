import Odd.WeaveCross

namespace E612.Odd.Weave
open Adaptive
open Joint (Spec)
def Slice (f : Nat → Bool) (a b : Nat) := ∀ i, a ≤ i → i < b → f i = true
variable {f : Nat → Bool} {g : Spec} {P : Book} {d : Data} {i a b c n : Nat}
theorem Slice.join (h : Slice f a b) (k : Slice f b c) : Slice f a c := by
  intro i lo hi
  by_cases hi' : i < b
  · exact h _ lo hi'
  exact k _ (by omega) hi

theorem atPart (f : Nat → Bool) (a n : Nat)
    (ok : loop (fun z => f (a+z)) n = true) : Slice f a (a+n) := by
  intro i lo hi
  have h := Adaptive.atIndex ok (show i-a < n by omega)
  rwa [Nat.add_sub_of_le lo] at h

def Chart (g : Spec) (P : Book) (d : Data) (a b : Nat) :=
  ∀ i, a ≤ i → i < b → Slice (root g P d i) 0 (178-3*i)

theorem Chart.join (h : Chart g P d a b) (k : Chart g P d b c) : Chart g P d a c := by
  intro i lo hi
  by_cases hi' : i < b
  · exact h _ lo hi'
  exact k _ (by omega) hi

theorem Chart.single (h : Slice (root g P d i) 0 (178-3*i)) : Chart g P d i (i+1) := by
  intro j lo hi
  rwa [show j=i by omega]

theorem geometry (g : Spec) (P : Book) (d : Data) (i a n : Nat)
    (ok : batch g P d i a n = true) : Slice (root g P d i) a (a+n) :=
  atPart _ _ _ ok

theorem horizontal (g : Spec) (d : Data) (a n : Nat)
    (ok : block g d a n = true) : Slice (row g d) a (a+n) :=
  atPart _ _ _ ok
end E612.Odd.Weave
