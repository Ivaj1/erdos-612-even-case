import Odd.WeavePack
import Odd.JointTile

/-! Check the join between the slope tree and the triangle indices. The
source labels are taken from the rotated triangle, never from a separate
list of unconstrained bounds. Both orientations are tested. -/
namespace E612.Odd.Weave.Rated
open E612.Words Adaptive
open Joint (permit)
set_option maxHeartbeats 2400000
variable {a : Rates} {P : Book} {i j k s h b I J K : ℕ} {d : Data}

theorem repeated_ok {x l n v m : ℕ} (hv : v < B) (hm : l ≤ m) (hm' : m < l+n)
    (ok : repeated x l n v = true) : dig x m = v := by
  have hi : m-l < n := by omega
  rw [repeated,Nat.beq_eq,shift_eq] at ok
  have e := ones_equation n
  rw [pack_ones] at e
  rw [show B^n-1=ones n*(B-1) by omega] at ok
  have eq := congrArg (fun y => dig y (m-l)) ok
  rw [dig_and,dig_right,Nat.sub_add_cancel hm,
      (Has.const n (B-1)).get (by intros; decide) hi,(Has.const n v).get (fun _ _ => hv) hi] at eq
  rw [B,Nat.and_two_pow_sub_one_eq_mod] at eq
  exact (Nat.mod_eq_of_lt (show dig x m < B from Nat.mod_lt _ bpos)).symm.trans eq

theorem same_ok (hs : s ≤ 1) (hb : b ≤ 1) (ht : I+J+K+1+b=2848)
    (hm : i+j+k+(s+1)*h=2848) (hi : i ≤ I ∧ I < i+h)
    (hj : j ≤ J ∧ J < j+h) (hk : k ≤ K ∧ K < k+h)
    (ok : same d j k s h = true) : cell d J (2*K+b) = datum d j k s h := by
  unfold same at ok
  split at ok
  next he =>
    subst h
    rw [mul_one] at hm
    rw [show J=j by omega,show K=k by omega,show b=s by omega]
    simp [datum,tag,cell]
  have p := Adaptive.atIndex ok (show J-j < h by omega)
  rw [Nat.add_sub_of_le hj.1] at p
  unfold datum cell
  congr 1
  apply repeated_ok (m:=2*K+b) (Nat.mod_lt _ bpos) _ _ p
  all_goals
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;>
      simp [first,width] at hm ⊢ <;> omega

def Local (a : Rates) (P : Book) (d : Data) (i j k b : ℕ) : Prop :=
  let x := cell d i (2*j+b)
  let y := cell d j (2*k+b)
  S P j k i b = (rise y:ℤ) ∧ Joint.limits a.s (fees y) ∧
    (∀ p q, 1 ≤ p → p ≤ 36 → 1 ≤ q → q < 36 → permit a.s i j b p q →
      fees x p ≤ offer y q) ∧
    ∀ q, 1 ≤ q → q < 36 → j ≤ Joint.single a.s q →
      (offer y q:ℤ) + a.credit q + room d y q ≤ fees y q + ((q:ℤ)-a.s.t)*rise y

theorem unit_ok (sz : Sound a) (hs : s ≤ 1) (hh : h ≤ 16) (hb : b ≤ 1)
    (ht : I+J+K+1+b=2848) (hm : i+j+k+(s+1)*h=2848)
    (hi : i ≤ I ∧ I < i+h) (hj : j ≤ J ∧ J < j+h) (hk : k ≤ K ∧ K < k+h)
    (hy : S P J K I b = (rise (datum d j k s h):ℤ))
    (hx : same d i j s h = true) (ok : unitCheck a d i j k s h = true) :
    Local a P d I J K b := by
  simp only [unitCheck,Bool.and_eq_true] at ok
  simp only [Local,same_ok hs hb ht hm hi hj hk ok.1.1,
    same_ok hs hb (show K+I+J+1+b=2848 by omega)
      (show k+i+j+(s+1)*h=2848 by omega) hk hi hj hx]
  refine ⟨hy,Joint.fees_le sz.1 _ (Bool.and_eq_true_iff.mp ok.2).1,?_,?_⟩
  · intro p t hp hp' ht' ht'' act
    have hs' := Nat.mul_le_mul hh hs
    apply incoming sz.1 (by omega) (by omega) (by omega) ok.1.2 hp hp' ht' ht''
    refine ⟨hj.1.trans act.1,?_⟩
    rcases act.2 with he | he
    · exact Or.inl he
    right
    refine le_trans ?_ he
    rw [add_mul,one_mul,mul_comm s] at hm
    have h₂ := Nat.mul_le_mul_right (min p t) (show h*s ≤ (I-i)+(J-j)+b by omega)
    have h₃ := Nat.mul_le_mul_left (I-i) (min_le_right p t)
    have h₄ := Nat.mul_le_mul_left (J-j) (min_le_left p t)
    rw [add_mul,add_mul] at h₂
    rw [Nat.sub_mul I i t] at h₃
    rw [Nat.sub_mul J j p] at h₄
    have h₅ := Nat.mul_le_mul_right t hi.1
    have h₆ := Nat.mul_le_mul_right p hj.1
    omega
  · intro q hq hq' act
    exact (local_ok sz (by omega) ok.2 hq hq' (hj.1.trans act)).2
end E612.Odd.Weave.Rated
