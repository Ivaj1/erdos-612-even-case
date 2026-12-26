import Odd.PrismWindow

/-! Subdivision into constant-slope leaves, with the two ranges
preserved under reflection. The geometric part follows ShearTile. -/
namespace E612.Odd.Prism
open Adaptive
open Joint (Spec Sized back)
set_option maxHeartbeats 2000000
variable {ρ : Spec} {P : ℕ → ℕ} {i j k s h b z I J K : ℕ} {f g e : Fees}

def Turn (ρ : Spec) (P : ℕ → ℕ) (i j k b : ℕ) (f g e : Fees) : Prop :=
  Joint.Turn ρ P i j k b f g e ∧
  Band ρ k i j (S P i j k b) f ∧ Band ρ i j k (S P j k i b) g ∧
  Band ρ j k i (S P k i j b) e

def Possible (ρ : Spec) (P : ℕ → ℕ) (i j k b : ℕ) : Prop := ∃ f g e, Turn ρ P i j k b f g e

theorem Turn.rotate (q : Turn ρ P i j k b f g e) : Turn ρ P j k i b g e f :=
  ⟨q.1.rotate,q.2.2.1,q.2.2.2,q.2.1⟩

theorem Possible.rotate (q : Possible ρ P i j k b) : Possible ρ P j k i b :=
  let ⟨_,_,_,q⟩ := q
  ⟨_,_,_,q.rotate⟩

theorem Possible.swap (q : Possible ρ P i j k b) : Possible ρ P j i k b := by
  obtain ⟨f,g,e,⟨a,c,h⟩,u,v,w⟩ := q
  refine ⟨back ρ j (S P j k i b) g,back ρ i (S P i j k b) f,back ρ k (S P k i j b) e,?_⟩
  unfold Turn Joint.Turn
  rw [S_swap P i j k,S_swap P k i j,S_swap P j k i]
  exact ⟨⟨a.reverse h c.2.2.1,h.reverse c a.2.2.1,c.reverse a h.2.2.1⟩,
    v.reflect a.1 a.2.2.1,u.reflect h.1 h.2.2.1,w.reflect c.1 c.2.2.1⟩

def Covers (ρ : Spec) (P : ℕ → ℕ) (i j k _s h : ℕ) :=
  ∀ I J K b : ℕ, I ≤ J → J ≤ K → I+J+K+1+b=2848 → b ≤ 1 →
    i ≤ I ∧ I < i+h → j ≤ J ∧ J < j+h → k ≤ K ∧ K < k+h → Possible ρ P I J K b

theorem leaf_ok (good : Good ρ) (sz : Sized ρ) (anc : Anchor P) (hs : s ≤ 1) (hh : h ≤ 16)
    (hm : i+j+k+(s+1)*h=2848) (q : leaf ρ P i j k s h z = true) : Covers ρ P i j k s h := by
  intro I J K b _ _ ht hb hi hj hk
  unfold leaf at q
  simp only [Bool.and_eq_true,Nat.beq_eq] at q
  obtain ⟨⟨⟨⟨⟨⟨⟨sum,flat⟩,A⟩,B⟩,C⟩,u⟩,v⟩,w⟩ := q
  have hs' := Nat.mul_le_mul hh hs
  have a := Joint.test_rule sz (by omega : k ≤ 2848) (by omega : i ≤ 2848) (by omega) A
  have c := Joint.test_rule sz (by omega : i ≤ 2848) (by omega : j ≤ 2848) (by omega) B
  have d := Joint.test_rule sz (by omega : j ≤ 2848) (by omega : k ≤ 2848) (by omega) C
  have a₁ := a.1
  have c₁ := c.1
  have d₁ := d.1
  have f₁ := a.2.1
  have f₂ := c.2.1
  obtain ⟨x,y⟩ := flat_ok anc hs hb ht hm hi hj hk (by omega) (by omega) flat
  have total := third P I J K b
  rw [add_mul,one_mul,mul_comm s] at hm
  refine ⟨fees (z >>> 51),fees (z >>> 891),fees (z >>> 1731),⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rw [y]
    exact c.sub hi.1 hj.1 (by omega)
  · rw [show S P K I J b = ((↑((z >>> 34)%131072 : ℕ)) : ℤ) by omega]
    exact d.sub hj.1 hk.1 (by omega)
  · rw [x]
    exact a.sub hk.1 hi.1 (by omega)

  · rw [x]; exact checked good u hk hi hj (by omega) hh (by omega) (by omega)
  · rw [y]; exact checked good v hi hj hk (by omega) hh (by omega) (by omega)
  · rw [show S P K I J b = ((↑((z >>> 34)%131072 : ℕ)) : ℤ) by omega]
    exact checked good w hj hk hi (by omega) hh (by omega) (by omega)

end E612.Odd.Prism
