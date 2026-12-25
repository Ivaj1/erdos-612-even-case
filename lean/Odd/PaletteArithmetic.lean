import Odd.PaletteLocal
/-! Consecutive layers are packed from opposite ends of a common palette. -/
namespace E612.Odd.Palette
open Finset
variable {a b c d i j k m p u w : ℕ}

def part (b u j : ℕ) := min u (b-j*u)

def Pivot (k a b c p u w : ℕ) : Prop :=
  ∃ m ≤ k, b ≤ m*u ∧ b+a ≤ m*u+(k-m)*p ∧ b+c ≤ m*u+(k-m)*w ∧
    b+a+c ≤ m*u+(k-m)*(p+w)

theorem Pivot.size (h : Pivot k a b c p u w) : b ≤ k*u := by
  obtain ⟨m,lt,le,_⟩ := h
  exact le.trans (Nat.mul_le_mul_right _ lt)

theorem decreasing (slot : i+1+j=k) (hm : m ≤ k) (le : i < m) (hp : u ≤ p) :
    m*u+(k-m)*p ≤ (i+1)*u+j*p := by
  have ha : m = i+1+(m-(i+1)) := by omega
  have hb : j = k-m+(m-(i+1)) := by omega
  nth_rw 1 [ha]
  rw [hb,Nat.add_mul,Nat.add_mul (k-m)]
  have := Nat.mul_le_mul_left (m-(i+1)) hp
  omega

theorem pair (slot : i+1+j=k) (hm : m ≤ k) (hb : b ≤ m*u)
    (both : b+a ≤ m*u+(k-m)*p) (hp : u ≤ p)
    (x : 0 < part b u i) (y : 0 < part a p j) :
    part b u i + part a p j ≤ u := by
  unfold part at *
  have lt : i < m := by
    by_contra! h
    have := Nat.mul_le_mul_right u h
    omega
  have := both.trans (decreasing slot hm lt hp)
  rw [Nat.succ_mul] at this
  omega

theorem both_ways (slot : i+1+j=k) (hm : m ≤ k) (hb : b ≤ m*u)
    (both : b+a ≤ m*u+(k-m)*p)
    (other : ∃ n ≤ k, a ≤ n*p ∧ a+b ≤ n*p+(k-n)*u)
    (x : 0 < part b u i) (y : 0 < part a p j) :
    part b u i + part a p j ≤ min u p := by
  rcases le_total u p with e|e
  · rw [min_eq_left e]
    exact pair slot hm hb both e x y
  · obtain ⟨n,h₁,h₂,h₃⟩ := other
    rw [min_eq_right e,add_comm]
    exact pair (by omega : j+1+i=k) h₁ h₂ h₃ e y x

theorem share {v z h l : ℕ} (slot : i+1+j=k)
    (left : Pivot k v a b h p u)
    (center : Pivot k a b c p u w)
    (right : Pivot k b c z u w l) (x : 0 < part b u i) :
    part b u i + part a p j + part c w j ≤ u := by
  obtain ⟨m,hm,hb,ha,hc,hall⟩ := center
  obtain ⟨f,hf,h₁,_,h₂,_⟩ := left
  obtain ⟨g,hg,h₃,h₄,_⟩ := right
  have xa := both_ways slot hm hb ha ⟨f,hf,h₁,h₂⟩ x
  have xc := both_ways slot hm hb hc ⟨g,hg,h₃,h₄⟩ x
  by_cases y : 0 < part a p j
  · specialize xa y
    by_cases z : 0 < part c w j
    · specialize xc z
      by_cases e : u ≤ p+w
      · unfold part at *
        have lt : i < m := by
          by_contra! h
          have := Nat.mul_le_mul_right u h
          omega
        have := hall.trans (decreasing slot hm lt e)
        rw [Nat.succ_mul,Nat.mul_add] at this
        omega
      · omega
    · omega
  · by_cases z : 0 < part c w j
    · specialize xc z
      omega
    · have : part b u i ≤ u := min_le_left _ _
      omega

theorem sum_part (b u k : ℕ) : ∑ i ∈ range k, part b u i = min b (k*u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,part]
    omega

end E612.Odd.Palette
