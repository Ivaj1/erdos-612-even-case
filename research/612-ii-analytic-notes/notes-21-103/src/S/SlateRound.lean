import SlateTax
namespace E612.Slate
open HalfCore
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r t m c h x y z p q w L R e D F G K H B : Int}
variable {a u v : Seq} {i j k n : Nat}

theorem barrier (mpos : 1≤m) (g : law r t a u) (i k : Nat) :
    total (tax r t m a u) i k≤phase m c (face a i) ↔
    total (tax r t m a u) i k≤phase m c (face a i)-phase m c (face a (i+k)) := by
  have hp : 0<3*m-1 := by omega
  have lt : phase m c (face a (i+k))<3*m-1 := Int.emod_lt_of_pos _ hp
  have lo : 0≤phase m c (face a (i+k)) := Int.emod_nonneg _ (by omega)
  have f:=shift m c g i k
  constructor
  · intro l
    suffices (3*m-1)*(r*t*k-total a (i+1) k+fold m c (face a i)-fold m c (face a (i+k)))≤0 by omega
    generalize r*t*k-total a (i+1) k+fold m c (face a i)-fold m c (face a (i+k))=q at *
    by_cases h : q≤0
    · have h' := Int.mul_nonneg (Int.le_of_lt hp) (show 0≤-q by omega)
      rw [Int.mul_neg] at h';omega
    · have h' :=Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (Int.le_of_lt hp)
      rw [Int.mul_one] at h';omega
  · omega

inductive Partition (r t m c : Int) (a u : Seq) : Nat → Nat → Prop
 | stop (i : Nat) : Partition r t m c a u i 0
 | cons {i k n : Nat} (h : total (tax r t m a u) i k≤phase m c (face a i))
      (hs : Partition r t m c a u (i+k) n) : Partition r t m c a u i (k+n)

theorem paid (mpos : 1≤m) (g : law r t a u) (h : Partition r t m c a u i n) :
    total (tax r t m a u) i n≤phase m c (face a i)-phase m c (face a (i+n)) := by
  induction h with
  | stop => simp [total]
  | @cons i k n h hs ih =>
    have := (barrier (c:=c) mpos g i k).mp h
    rw [join,←Nat.add_assoc];omega

theorem safe (mpos : 1≤m) (g : law r t a u) (p : per n a)
    (h : Partition r t m c a u i n) : r*t*n≤ total a 0 n := by
  have w:=paid mpos g h
  rw [scaled m g p,show face a (i+n)=face a i by unfold face;rw [show i+n+1=i+1+n by omega,p,p]] at w
  by_cases e : total a 0 n<r*t*n
  · have :=Int.mul_pos (show 0<3*m-1 by omega) (show 0<r*t*n-total a 0 n by omega)
    omega
  · omega
end E612.Slate
