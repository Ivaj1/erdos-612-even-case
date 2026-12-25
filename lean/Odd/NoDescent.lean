import Odd.Projection

/-! A limitation on unconditional rank induction. Even a two-periodic
excess sequence need not descend, including after tripling the period or
allowing an arbitrary new period. These are positive-mass test words. -/
namespace E612.Odd.Phase
open Scalar

def alt (x y i : ℕ) := if i%2=0 then x else y

theorem two (x y : ℕ) : Function.Periodic (alt x y) 2 := fun i => by simp [alt]

def trial (r t x y p q : ℕ) :=
  2 < r ∧ 0 < t ∧ t < x ∧ t < y ∧ 0 < p ∧ 0 < q ∧
  x+y+x = t*(3*r-1)+q ∧ y+x+y = t*(3*r-1)+p ∧
  contact (2*r) x y x p q p ∧ contact (2*r) y x y q p q ∧
  2*r*t < x+y ∧ 2*(r-1)*p*q < (x-t)*q+(y-t)*p

instance (r t x y p q : ℕ) : Decidable (trial r t x y p q) := by unfold trial;infer_instance

def blocked (r t x y p q : ℕ) : Prop :=
  Word (2*r) (t*(3*r-1)) 2 (alt x y) (alt p q) ∧ 2*r*t < x+y ∧
    ¬∃ n b, Word (2*(r-1)) (t*(3*(r-1)-1)) n b (alt p q)

theorem barrier {r t x y p q : ℕ} (h : trial r t x y p q) : blocked r t x y p q := by
  obtain ⟨hr,ht,hx,hy,hp,hq,e,f,one,other,total,neg⟩ := h
  refine ⟨⟨by decide,two _ _,two _ _,?_,?_,?_,?_⟩,total,?_⟩
  · intro i;unfold alt;split <;> omega
  · intro i;unfold alt;split <;> omega
  · intro i
    rcases (show i%2=0 ∨ i%2=1 by omega) with z|z
    · simpa [alt,z,show (i+1)%2=1 by omega] using e
    · simpa [alt,z,show (i+1)%2=0 by omega] using f
  · intro i
    rcases (show i%2=0 ∨ i%2=1 by omega) with z|z
    · simpa [alt,z,show (i+1)%2=1 by omega] using contact_pivot one
    · simpa [alt,z,show (i+1)%2=0 by omega] using contact_pivot other
  rintro ⟨n,b,g⟩
  have q₀ := g.eq 0
  have q₁ := g.eq 1
  have q₂ := g.eq 2
  have q₃ := g.eq 3
  have q₄ := g.eq 4
  have b₀ := g.pair 0
  have b₂ := g.pair 2
  have b₄ := g.pair 4
  norm_num [alt] at q₀ q₁ q₂ q₃ q₄ b₀ b₂ b₄
  have eq : t*(3*r-1) = t*(3*(r-1)-1) + 3*t := by
    nth_rw 1 [show 3*r-1=3*(r-1)-1+3 by omega]
    ring
  have ev : b 0+b 2+b 4 = 3*(x-t) := by omega
  have od : b 1+b 3+b 5 = 3*(y-t) := by omega
  linarith only [b₀,b₂,b₄,neg,congrArg (· * q) ev,congrArg (· * p) od]

theorem barrier5 : blocked 113 5 560 573 16 3 := barrier (by decide +kernel)
theorem barrier6 : blocked 17 6 98 108 14 4 := barrier (by decide +kernel)
theorem barrier7 : blocked 33 7 228 235 12 5 := barrier (by decide +kernel)
theorem barrier8 : blocked 21 8 158 185 32 5 := barrier (by decide +kernel)
theorem barrier9 : blocked 17 9 147 162 21 6 := barrier (by decide +kernel)
end E612.Odd.Phase
