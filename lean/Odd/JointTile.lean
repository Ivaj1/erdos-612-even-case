import Odd.AdaptiveSurface
import Odd.JointTest

namespace E612.Odd.Joint
open E612.Odd.Adaptive
set_option maxHeartbeats 1500000
variable {ρ : Spec} {P : ℕ → ℕ} {i j k s h b z I J K : ℕ} {f g e : Fees} {d r : ℤ}

def Turn (ρ : Spec) (P : ℕ → ℕ) (i j k b : ℕ) (f g e : Fees) : Prop :=
  Rule ρ i j b (S P j k i b) f g ∧ Rule ρ j k b (S P k i j b) g e ∧ Rule ρ k i b (S P i j k b) e f

def Possible (ρ : Spec) (P : ℕ → ℕ) (i j k b : ℕ) : Prop := ∃ f g e, Turn ρ P i j k b f g e

theorem Turn.rotate (q : Turn ρ P i j k b f g e) : Turn ρ P j k i b g e f :=
  ⟨q.2.1,q.2.2,q.1⟩

theorem Possible.rotate (q : Possible ρ P i j k b) : Possible ρ P j k i b := by
  obtain ⟨_,_,_,q⟩ := q
  exact ⟨_,_,_,q.rotate⟩

def back (ρ : Spec) (j : ℕ) (d : ℤ) (g : Fees) : Fees := fun p =>
  if p < 36 ∧ j ≤ single ρ p
  then max 0 ((ρ.budget:ℤ)-g p-((p:ℤ)-ρ.t)*d+ρ.credit p) else 0

theorem Rule.back_limits (q : Rule ρ i j b d f g) (hf : limits ρ f) :
    limits ρ (back ρ j d g) := by
  intro p hp hp'
  unfold back
  split
  next h =>
    have h₀ := hf 36 (by decide) (by decide)
    have h₁ := q.2.2.2 36 p (by decide) (by decide) hp h.1 ⟨h.2,Or.inl rfl⟩
    omega
  · omega

theorem Rule.reverse (q : Rule ρ i j b d f g) (a : Rule ρ k i b r e f) (he : limits ρ e) :
    Rule ρ j i b r (back ρ j d g) (back ρ i r f) := by
  refine ⟨a.1,a.2.1,a.back_limits he,?_⟩
  intro p t hp hp' ht ht' act
  have ha := a.2.2.1 t ht (by omega)
  unfold back
  rw [ite_eq_left (show t < 36 ∧ i ≤ single ρ t from ⟨ht',act.1⟩)]
  split
  next hh =>
    have forward : permit ρ i j b t p := by
      refine ⟨hh.2,Or.inr ?_⟩
      rw [min_comm t p,add_comm (i*p),show joint ρ t p = joint ρ p t by unfold joint; rw [mul_comm t,add_comm t,max_comm t]]
      exact act.2.resolve_left (by omega)
    have := q.2.2.2 t p ht (by omega) hp hh.1 forward
    omega
  · omega

theorem Possible.swap (q : Possible ρ P i j k b) : Possible ρ P j i k b := by
  obtain ⟨f,g,e,a,c,h⟩ := q
  refine ⟨back ρ j (S P j k i b) g,back ρ i (S P i j k b) f,back ρ k (S P k i j b) e,?_⟩
  unfold Turn
  rw [S_swap P i j k,S_swap P k i j,S_swap P j k i]
  exact ⟨a.reverse h c.2.2.1,h.reverse c a.2.2.1,c.reverse a h.2.2.1⟩

theorem Rule.sub (q : Rule ρ i j (h*s) d f g) (hi : i ≤ I) (hj : j ≤ J)
    (wide : i+j+h*s ≤ I+J+b) : Rule ρ I J b d f g := by
  refine ⟨q.1,q.2.1,q.2.2.1,?_⟩
  intro p t hp hp' ht ht' act
  apply q.2.2.2 p t hp hp' ht ht'
  refine ⟨hj.trans act.1,?_⟩
  rcases act.2 with he | he
  · exact Or.inl he
  right
  refine le_trans ?_ he
  have h₂ := Nat.mul_le_mul_right (min p t) (show h*s ≤ (I-i)+(J-j)+b by omega)
  have h₃ := Nat.mul_le_mul_left (I-i) (min_le_right p t)
  have h₄ := Nat.mul_le_mul_left (J-j) (min_le_left p t)
  rw [add_mul,add_mul] at h₂
  rw [Nat.sub_mul I i t] at h₃
  rw [Nat.sub_mul J j p] at h₄
  have h₅ := Nat.mul_le_mul_right t hi
  have h₆ := Nat.mul_le_mul_right p hj
  omega

def Covers (ρ : Spec) (P : ℕ → ℕ) (i j k _s h : ℕ) :=
  ∀ I J K b : ℕ, I ≤ J → J ≤ K → I+J+K+1+b=2848 → b ≤ 1 →
    i ≤ I ∧ I < i+h → j ≤ J ∧ J < j+h → k ≤ K ∧ K < k+h → Possible ρ P I J K b

theorem leaf_ok (sz : Sized ρ) (anc : Anchor P) (hs : s ≤ 1) (hh : h ≤ 16)
    (hm : i+j+k+(s+1)*h=2848) (q : leaf ρ P i j k s h z = true) : Covers ρ P i j k s h := by
  intro I J K b _ _ ht hb hi hj hk
  unfold leaf at q
  simp only [Bool.and_eq_true,Nat.beq_eq] at q
  obtain ⟨⟨⟨⟨sum,flat⟩,A⟩,B⟩,C⟩ := q
  have hs' := Nat.mul_le_mul hh hs
  have a := test_rule sz (by omega : k ≤ 2848) (by omega : i ≤ 2848) (by omega) A
  have c := test_rule sz (by omega : i ≤ 2848) (by omega : j ≤ 2848) (by omega) B
  have d := test_rule sz (by omega : j ≤ 2848) (by omega : k ≤ 2848) (by omega) C
  have f₁ := a.2.1
  have f₂ := c.2.1
  obtain ⟨x,y⟩ := flat_ok anc hs hb ht hm hi hj hk (by omega) (by omega) flat
  have v := third P I J K b
  rw [add_mul,one_mul,mul_comm s] at hm
  refine ⟨fees (z >>> 51),fees (z >>> 891),fees (z >>> 1731),?_,?_,?_⟩
  · rw [y]
    exact c.sub hi.1 hj.1 (by omega)
  · rw [show S P K I J b = ((↑((z >>> 34)%131072 : ℕ)) : ℤ) by omega]
    exact d.sub hj.1 hk.1 (by omega)
  · rw [x]
    exact a.sub hk.1 hi.1 (by omega)

end E612.Odd.Joint
