import Odd.ShearCore
import Odd.JointTile

/-! A reflected low-cap coupon is exactly its complement. On a dyadic
leaf the two extreme coordinates enclose all its unit triangles. -/
namespace E612.Odd.Shear
open E612.Odd.Adaptive
open Joint (Spec Sized single back)
set_option maxHeartbeats 2500000
variable {ρ : Spec} {P : ℕ → ℕ} {i j k s h b z I J K : ℕ} {f g e : Fees} {d : ℤ}

def Band (ρ : Spec) (i j k : ℕ) (d : ℤ) (g : Fees) : Prop :=
  ∀ w : ℕ, 1 ≤ w → w < ρ.t → j ≤ single ρ w →
    let m := (spanCost ρ:ℤ)+((ρ.t:ℤ)-w)*33423
    let z := (ρ.budget:ℤ)+ρ.credit w
    2*g w + (i:ℤ)*rate ρ ≤ m+z+k*rate ρ ∧
      z+2*((ρ.t:ℤ)-w)*d+(k:ℤ)*rate ρ ≤ m+2*g w+(i:ℤ)*rate ρ

theorem Band.reflect (sz : Sized ρ) (ok : Band ρ i j k d g)
    (hd : 33423 ≤ d) (hg : Joint.limits ρ g) :
    Band ρ k j i d (back ρ j d g) := by
  intro w hw low act
  have h₀ := sz.2.1
  have bounds := ok w hw low act
  have le := (hg w hw (by omega)).2
  have sign := mul_nonpos_of_nonpos_of_nonneg (by omega : (w:ℤ)-ρ.t ≤ 0) (by omega : 0 ≤ d)
  have c := Int.natCast_nonneg (ρ.credit w)
  simp only [back,ite_eq_left (show w < 36 ∧ j ≤ single ρ w by omega),
    max_eq_right (by omega : 0 ≤ (ρ.budget:ℤ)-g w-((w:ℤ)-ρ.t)*d+ρ.credit w)]
  constructor <;> linarith only [bounds.1,bounds.2]

theorem checked {x D : ℕ} (q : band ρ i j k h D (lab x) = true)
    (hi : i ≤ I ∧ I < i+h) (hj : j ≤ J ∧ J < j+h) (hk : k ≤ K ∧ K < k+h) :
    Band ρ I J K D (fees x) := by
  intro w hw low act
  unfold band at q
  have r := atIndex q (show w-1 < ρ.t-1 by omega)
  simp only [Nat.sub_add_cancel hw,checkOne,Nat.blt_eq,Bool.or_eq_true,Bool.and_eq_true,
    Nat.ble_eq] at r
  have a := r.resolve_left (by omega)
  have b := Nat.mul_le_mul_right (rate ρ) (show I ≤ i+h by omega)
  have c := Nat.mul_le_mul_right (rate ρ) hi.1
  have e := Nat.mul_le_mul_right (rate ρ) (show K ≤ k+h by omega)
  have f := Nat.mul_le_mul_right (rate ρ) hk.1
  unfold fees
  dsimp only
  zify [Nat.le_of_lt low] at a b c e f
  constructor <;> linarith only [a.1,a.2,b,c,e,f]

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

theorem Possible.swap (q : Possible ρ P i j k b) (sz : Sized ρ) : Possible ρ P j i k b := by
  obtain ⟨f,g,e,⟨a,c,h⟩,u,v,w⟩ := q
  refine ⟨back ρ j (S P j k i b) g,back ρ i (S P i j k b) f,back ρ k (S P k i j b) e,?_⟩
  unfold Turn Joint.Turn
  rw [S_swap P i j k,S_swap P k i j,S_swap P j k i]
  exact ⟨⟨a.reverse h c.2.2.1,h.reverse c a.2.2.1,c.reverse a h.2.2.1⟩,
    v.reflect sz a.1 a.2.2.1,u.reflect sz h.1 h.2.2.1,w.reflect sz c.1 c.2.2.1⟩

def Covers (ρ : Spec) (P : ℕ → ℕ) (i j k _s h : ℕ) :=
  ∀ I J K b : ℕ, I ≤ J → J ≤ K → I+J+K+1+b=2848 → b ≤ 1 →
    i ≤ I ∧ I < i+h → j ≤ J ∧ J < j+h → k ≤ K ∧ K < k+h → Possible ρ P I J K b

theorem leaf_ok (sz : Sized ρ) (anc : Anchor P) (hs : s ≤ 1) (hh : h ≤ 16)
    (hm : i+j+k+(s+1)*h=2848) (q : leaf ρ P i j k s h z = true) : Covers ρ P i j k s h := by
  intro I J K b _ _ ht hb hi hj hk
  unfold leaf at q
  simp only [Bool.and_eq_true,Nat.beq_eq] at q
  obtain ⟨⟨⟨⟨⟨⟨⟨sum,flat⟩,A⟩,B⟩,C⟩,u⟩,v⟩,w⟩ := q
  have hs' := Nat.mul_le_mul hh hs
  have a := Joint.test_rule sz (by omega : k ≤ 2848) (by omega : i ≤ 2848) (by omega) A
  have c := Joint.test_rule sz (by omega : i ≤ 2848) (by omega : j ≤ 2848) (by omega) B
  have d := Joint.test_rule sz (by omega : j ≤ 2848) (by omega : k ≤ 2848) (by omega) C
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

  · rw [x]; exact checked u hk hi hj
  · rw [y]; exact checked v hi hj hk
  · rw [show S P K I J b = ((↑((z >>> 34)%131072 : ℕ)) : ℤ) by omega]
    exact checked w hj hk hi

end E612.Odd.Shear
