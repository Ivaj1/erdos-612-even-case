import TarnCut
namespace E612.Tarn
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Headland


theorem Mix.pos (m : Mix r b A B u v n) : 0<u+v := by
  rw [m.eq];exact Int.mul_pos m.den (by have :=m.size;omega)

theorem addOk {s : Slice} {t : Edge} (m : Mix r b A B u v n)
    (a : s.ok u v n j) (c : t.valid u v n j) : (s.add t).ok u v n j := by
  unfold Edge.valid at c
  unfold Slice.add
  split
  next h =>
    refine widenHi a ?_ m.first m.last
    have :=Int.mul_le_mul_of_nonneg_right (divLower (-t.ca) h) m.first
    have :=Int.mul_le_mul_of_nonneg_right (divLower (-t.cb) h) m.last
    apply Classical.byContradiction;intro z
    have :=Int.mul_pos h (show 0<10*n*j-(-(-t.ca/t.dx)*u+ -(-t.cb/t.dx)*v) by omega)
    grind
  split
  next h =>
    have w : 0< -t.dx := by omega
    refine widenLo a ?_ m.first m.last
    have :=Int.mul_le_mul_of_nonneg_right (divLower (-t.ca) w) m.first
    have :=Int.mul_le_mul_of_nonneg_right (divLower (-t.cb) w) m.last
    apply Classical.byContradiction;intro z
    have :=Int.mul_pos w (show 0<(-t.ca/ -t.dx)*u+(-t.cb/ -t.dx)*v-10*n*j by omega)
    grind
  split
  next h =>
    rw [show t.dx=0 by omega,Int.zero_mul] at c
    have :=Int.mul_le_mul_of_nonneg_right (show t.ca≤-1 by omega) m.first
    have :=Int.mul_le_mul_of_nonneg_right (show t.cb≤-1 by omega) m.last
    have :=m.pos;grind
  exact a

theorem feasible {s : Slice} (m : Mix r b A B u v n)
    (a : s.ok u v n j) : s.low≤s.high := by
  have :=a.2
  apply Classical.byContradiction;intro z
  have :=Int.mul_pos (show 0<s.low-s.high by omega) m.pos
  grind

theorem initial (m : Mix r b A B u v n) (p : 0<k)
    (c : Fit (k*r) (k*b) (k*j) y x q w) : beginSlice.ok u v n j := by
  have i : 0≤j := by
    have :=c.low.1
    by_cases h : j<0
    · have :=Int.mul_pos p (show 0< -j by omega);grind
    omega
  have f : j≤8500*r := by
    have :=c.low.2.1
    apply Classical.byContradiction;intro z
    have :=Int.mul_pos p (show 0<j-8500*r by omega);grind
  have :=Int.mul_nonneg (show 0≤n by have :=m.den;omega) i
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤n by have :=m.den;omega)
  have :=m.eq
  simp only [beginSlice,Slice.ok,Box.covers,Box.left,Box.right]
  grind

def applyUpper (t : Wall) (xs : List Wall) (z : Slice) : Slice :=
  if t.dy>0 then xs.foldl (fun w h=>if h.dy<0 then w.add (cut t h) else w) z
  else if t.dy=0 then z.add ⟨t.dx,t.ca,t.cb⟩ else z

theorem upperOk (m : Mix r b A B u v n) (p : 0<k) (t : Wall) (xs : List Wall)
    (d : t.valid u v n k j y) (e : ∀ h∈xs,h.valid u v n k j y)
    (z : Slice) (g : z.ok u v n j) : (applyUpper t xs z).ok u v n j := by
  unfold applyUpper
  split
  next c =>
    induction xs generalizing z with
    | nil => exact g
    | cons h xs ih =>
      rw [List.foldl_cons]
      apply ih (fun h a=>e h (by simp [a]))
      split
      next a => exact addOk m g (eliminate d (e h (by simp)) c a p)
      exact g
  split
  next c => exact addOk m g (vertical d c p)
  exact g

end E612.Tarn
