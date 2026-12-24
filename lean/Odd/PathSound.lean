import Odd.PathRun

namespace E612.Odd.PathCode
open Stroke
set_option maxHeartbeats 1500000

theorem finish {r t d s x n a c p l mass z : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (h : scan r t d s x n a c p l mass z = true) :
    ∃ e i j, Line (2*r) d ⟨c,p⟩ a e s i j ∧ At (2*r) d e (seam s) x ∧
      mass+j+s < r*t*(l+i+1) := by
  induction n generalizing a c p l mass z with
  | zero =>
    simp only [scan,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    obtain ⟨⟨⟨rfl,g⟩,size⟩,loss⟩ := h
    refine ⟨_,0,0,.nil _ _,⟨Nat.zero_lt_one,hs,?_,size⟩,loss⟩
    rw [seam_groups]
    exact g
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    obtain ⟨e,i,j,tail,close,loss⟩ := ih h.2
    have front := stride_ok hr h.1
    refine ⟨_,_,_,front.join tail,close,?_⟩
    rwa [← Nat.add_assoc mass,← Nat.add_assoc l]

theorem attach {k d x y z a b i j : ℕ} {f c e : Tile}
    (front : Start k d f x c y a b) (tail : Line k d c y e z i j) :
    Start k d f x e z (a+i) (b+j) := by
  cases front with
  | cons ha hg h =>
    rw [Nat.succ_add,Nat.add_assoc]
    exact .cons ha hg (h.join tail)

theorem checked {r t s x u v w n z : ℕ} (h : check r t s x u v w n z = true) :
    ¬Claim r (t*(3*r-1)) := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hr,ht⟩,hs⟩,hs'⟩,hx⟩,first⟩,rest⟩ := h
  obtain ⟨e,i,j,tail,close,loss⟩ := finish hr hs rest
  have front := single_ok hr first
  exact endpoint hr ht rfl (attach front tail) (by omega) hs (by omega) hx close loss

theorem sound {r t z : ℕ} (h : data r t z = true) : ¬Claim r (t*(3*r-1)) :=
  checked h

end E612.Odd.PathCode
