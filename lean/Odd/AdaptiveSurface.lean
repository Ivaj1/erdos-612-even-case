import Odd.AdaptiveCollect
import Mathlib.Tactic.SplitIfs

/-! The table assigns one height to each point of the sorted sector. Equal
coordinates have centre height. Rotating a vertex preserves its height and
reflecting it gives the complementary height. -/
namespace E612.Odd.Adaptive
open E612.Words

variable {P : Nat → Nat} {i j k s h x y b : Nat}

theorem sector_le (P : Nat → Nat) (i j : Nat) : sector P i j ≤ 8388607 :=
  cut_le _ (by decide : 8388607 < B) (by decide : 0 < 1)

theorem V_le (P : Nat → Nat) (i j k : Nat) : V P i j k ≤ 14000000 := by
  unfold V
  split_ifs <;> first | exact Nat.sub_le _ _ | exact Nat.le_trans (sector_le _ _ _) (by decide) | decide

theorem V_rotate (P : Nat → Nat) (i j k : Nat) : V P i j k = V P j k i := by
  unfold V
  split_ifs <;> first | rfl | omega

theorem V_swap (P : Nat → Nat) (i j k : Nat) :
    V P i j k + V P j i k = 14000000 := by
  have := sector_le P i j
  have := sector_le P j i
  have := sector_le P i k
  have := sector_le P k i
  have := sector_le P j k
  have := sector_le P k j
  unfold V
  split_ifs <;> omega

def Anchor (P : Nat → Nat) := loop (anchors P) 950 = true

theorem sorted (a : Anchor P) (hij : i ≤ j) (hjk : j ≤ k) (tot : i+j+k=2848) :
    V P i j k = sector P i j := by
  have h := atIndex (f:=anchors P) a (by omega : i < 950)
  unfold anchors at h
  rw [Bool.and_eq_true,Nat.beq_eq] at h
  by_cases e : i = j
  · subst j; simp [V,h.1]
  by_cases f : j = k
  · have hh := h.2
    rw [ite_eq_left (by omega),Nat.beq_eq,show (2848-i)/2=j by omega] at hh
    rw [V,ite_eq_left (by omega),hh]
  simp [V,e,f,show i ≠ k by omega,show i < j by omega,show j < k by omega]

/-- The rise associated with the first coordinate in a unit triangle. -/
def S (P : Nat → Nat) (i j k s : Nat) : Int :=
  let v := (V P (i+s) (j+1-s) (k+s) : Int)
  let w := (V P (i+s) (j+s) (k+1-s) : Int)
  if s = 0 then 65536 + v - w else 65536 + w - v

theorem S_swap (P : Nat → Nat) (i j k s : Nat) : S P i k j s = S P i j k s := by
  have a := V_swap P (j+s) (k+1-s) (i+s)
  have b := V_swap P (j+1-s) (k+s) (i+s)
  unfold S
  simp only
  rw [V_rotate P (i+s) (k+1-s),V_rotate P (i+s) (k+s),
    V_rotate P (i+s) (j+1-s),V_rotate P (i+s) (j+s)]
  split <;> omega

def Slopes (P : Nat → Nat) (i j k s x y : Nat) :=
  S P i j k s = x ∧ S P j k i s = y

theorem reform (h : scalar P i j k s x y = true) : Slopes P i j k s x y := by
  unfold scalar tri at h
  unfold Slopes S
  simp only
  rw [V_rotate P (j+s) (k+1-s),V_rotate P (j+s) (k+s)]
  rw [V_rotate P (k+1-s) (i+s),V_rotate P (k+s) (i+1-s)]
  split at h <;> simp only [Bool.and_eq_true,Nat.beq_eq] at h <;>
    split_ifs <;> omega

theorem third (P : Nat → Nat) (i j k s : Nat) :
    S P i j k s + S P j k i s + S P k i j s = 196608 := by
  unfold S
  simp only
  rw [V_rotate P (j+s) (k+1-s),V_rotate P (j+s) (k+s),
      V_rotate P (k+1-s) (i+s),V_rotate P (k+s) (i+1-s),V_rotate P (k+s) (i+s)]
  split <;> omega

theorem segment (P : Nat → Nat) (i j n a : Nat) (ha : a < n) :
    dig (seg P i j n) a = sector P i (j+a) := by
  unfold sector seg cut
  rw [dig_and,dig_and, (Has.const n _).get (by intro _ _; decide) ha,
    (Has.const 1 _).get (by intro _ _; decide) (by decide), dig_right, dig_right,
    Nat.zero_add,Nat.add_comm a]

theorem seg_has (P : Nat → Nat) (i j n : Nat) :
    Has n (seg P i j n) (fun k => sector P i (j+k)) := by
  have h : Has n (seg P i j n) (dig (seg P i j n)) :=
    has_cut _ _ (by decide : 8388607 < B)
  unfold Has at h ⊢
  rw [← h]
  apply Nat.le_antisymm <;> apply pack_mono <;> intro k hk <;> rw [segment _ _ _ _ _ hk] <;> exact Nat.le_refl _

theorem read_sum {m n i j x : Nat} (hm : m < n) (h : x ≤ 131071) :
    dig (ones n*x+seg P i j n) m = x + sector P i (j+m) := by
  apply ((Has.const n x).add (seg_has P i j n)).get _ hm
  intro k hk
  have := sector_le P i (j+k)
  unfold B; omega

theorem read_line {m n : Nat} (h : line P i j b n x y = true)
    (hx : x ≤ 131071) (hy : y ≤ 131071) (hm : m < n) (hb₀ : b ≤ 1) :
    tri b (sector P (i+1-b) (j+m+b)) (sector P (i+b) (j+m+1-b))
      (sector P (i+b) (j+m+b)) x y = true := by
  unfold line at h
  unfold tri
  simp only at h
  rw [show j+m+b=j+b+m by omega,show j+m+1-b=j+1-b+m by
    by_cases he : b ≤ j+1
    · omega
    · omega]
  split at h
  all_goals
    simp only [Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨ha,hb⟩ := h
    have e := congrArg (fun z => dig z m) ha
    have f := congrArg (fun z => dig z m) hb
    simp only [read_sum hm hx, read_sum hm hy, read_sum (x:=65536) hm (by decide)] at e f
    split_ifs; simp only [Bool.and_eq_true,Nat.beq_eq]; omega

theorem flat_ok {I J K : Nat} (a : Anchor P) (_hs : s ≤ 1) (hb : b ≤ 1)
    (ht : I+J+K+1+b=2848) (hm : i+j+k+(s+1)*h=2848)
    (hi : i ≤ I ∧ I < i+h) (hj : j ≤ J ∧ J < j+h) (hk : k ≤ K ∧ K < k+h)
    (hx : x ≤ 131071) (hy : y ≤ 131071) (f : flat P i j k s h x y = true) :
    Slopes P I J K b x y := by
  apply reform
  unfold flat at f
  split at f
  next e =>
    rw [e,Nat.mul_one] at hm
    rwa [show I=i by omega,show J=j by omega,show K=k by omega,show b=s by omega]
  rw [Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at f
  have hh := atIndex f.2 (by omega : I-i < h)
  rw [Bool.and_eq_true] at hh
  have sub : line P I (j+lower s h (I-i) b) b (len s h (I-i) b) x y = true := by
    rw [Nat.add_sub_of_le hi.1] at hh
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact hh.1
    exact hh.2
  rw [Nat.add_mul,Nat.one_mul] at hm
  let m := J-(j+lower s h (I-i) b)
  have he : j+lower s h (I-i) b+m = J := by unfold m lower; omega
  have hl : m < len s h (I-i) b := by
    unfold m len lower
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have h₀ := read_line sub hx hy hl hb
  rw [he] at h₀
  unfold scalar
  rw [sorted a (by omega) (by omega) (by omega),
    sorted a (by omega) (by omega) (by omega),sorted a (by omega) (by omega) (by omega)]
  exact h₀

end E612.Odd.Adaptive
