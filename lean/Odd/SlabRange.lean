import Odd.SlabCheck

/-! Project a frontier to one interval of row indices without scanning
individual cells or trusting a search for its endpoints. -/
namespace E612.Odd.Cross.Strip.Slab
open Fixed
set_option maxHeartbeats 4000000
variable {a b p q w x z D : ℕ}

structure Bounds (a b : ℕ) : Prop where
  low : 193 ≤ a
  ordered : a ≤ b
  high : b ≤ 205

theorem least_bound (pos : 0<D) (h : least x z q D ≤ p) : q*x ≤ D*p := by
  have c : (x*q+D-1)/D ≤ p := by unfold least at h;omega
  rw [Nat.div_le_iff_le_mul pos] at c
  rw [Nat.mul_comm q x,Nat.mul_comm D p]
  omega

theorem least_tight (pos : 0<D) (h : p=least x z q D) :
    (p-1)*D ≤ q*x ∨ z+p ≤ q+1 := by
  by_cases hi : p≤1 ∨ p≤q+1-z
  · rcases hi with l|l
    · left;rw [show p-1=0 by omega,zero_mul];omega
    have := (least_pos x z q D).1
    right;omega
  have c : p ≤ (x*q+D-1)/D := by unfold least at h;omega
  rw [Nat.le_div_iff_mul_le pos] at c
  rw [Nat.sub_mul,one_mul,Nat.mul_comm q x]
  omega

variable (h : Front a b x z q p w)
include h

theorem live :
    0<p ∧ 0<w ∧ q<z+p ∧ q<x+w ∧ x<width b ∧ z<width b ∧
    z+p-q<width b ∧ x+w-q<width b ∧ x+z≤ceiling b p q w := by
  have pm := h.pm
  have wm := h.wm
  have u := least_pos x z q (den a b x z q)
  have v := least_pos z x q (den a b x z q)
  have l := h.ll.1
  have r := h.rr.1
  unfold width ceiling
  omega

theorem sum_den : den a b x z q + minus a b q = plus a b q + x+z := by
  have pos := h.pos
  unfold den at *
  unfold minus plus
  simp only at pos ⊢
  omega

theorem required : floorSum q ≤ p+w := by
  rw [h.sum];exact le_max_right _ _

theorem tight (high : floorSum q < p+w) :
    (p-1)*den a b x z q ≤ q*x ∨ z+p ≤ q+1 := by
  have pm := h.pm
  have wm := h.wm
  have s := h.sum
  exact least_tight h.pos (by omega)

theorem exact_low (ha : 193≤a) (low : q≤13) (high : floorSum q < p+w) :
    (p-1)*den a b x z q ≤ q*x := by
  rcases tight h high with t|edge
  · exact t
  have m : plus a b q + q + 1 ≤ minus a b q := by
    have u := Nat.mul_le_mul_left (2*a) low
    simp [plus,minus,low];omega
  have ds := sum_den h
  exact Nat.mul_le_mul (by omega) (by omega)

theorem first_ok : firstD a b p q w ≤ den a b x z q := by
  unfold firstD
  by_cases hi : q<p+w
  · have c := Nat.mul_le_mul_left q (le_of_eq (sum_den h))
    have u := least_bound h.pos h.pm
    have v := least_bound h.pos h.wm
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_sub,Nat.sub_mul,Nat.add_mul]
    simp only [Nat.mul_add] at c
    rw [mul_comm p,mul_comm w];omega
  simp [show p+w-q=0 by omega]

theorem last_ok (ha : 193≤a) : den a b x z q ≤ lastD a b p q w := by
  let d := den a b x z q
  have ds := sum_den h
  have s : d ≤ plus a b q+ceiling b p q w-minus a b q := by
    have l := (live h).2.2.2.2.2.2.2.2
    unfold d;omega
  have u : p+w<q → d ≤ q*(plus a b q-minus a b q)/(q-(p+w)) := by
    intro hi
    have l := least_bound h.pos h.pm
    have r := least_bound h.pos h.wm
    rw [Nat.le_div_iff_mul_le (by omega : 0<q-(p+w)),Nat.mul_sub,Nat.mul_add,Nat.mul_sub]
    have c := congrArg (fun n => q*n) ds
    simp only [Nat.mul_add] at c
    unfold d;rw [Nat.mul_comm (den a b x z q) q]
    omega
  have v : q≤13 ∧ floorSum q<p+w ∧ q+2<p+w →
      d ≤ q*(minus a b q-plus a b q)/(p+w-(q+2)) := by
    rintro ⟨l,e,t⟩
    have i := exact_low h ha l e
    have j := exact_low h.reverse ha l (by omega)
    have f : den a b z x q=den a b x z q := by unfold den;dsimp;omega
    rw [f] at j
    rw [Nat.le_div_iff_mul_le (by omega : 0<p+w-(q+2)),mul_comm d,Nat.sub_mul,Nat.add_mul,
      Nat.add_mul,Nat.mul_sub]
    rw [Nat.sub_mul,one_mul] at i j
    have c := congrArg (fun n => q*n) ds
    simp only [Nat.mul_add] at c
    unfold d;omega
  unfold lastD
  dsimp only
  split_ifs <;> repeat' first | exact s | exact u (by assumption) | exact v (by assumption) | apply le_min

theorem lower (ha : 193≤a) : first a b p q w ≤ z := by
  have hm := sum_den h
  have zq := h.lo
  have l := live h
  have u := least_bound h.pos h.pm
  have v := Nat.mul_le_mul_left (p-q) (last_ok h ha)
  rw [Nat.sub_mul] at v
  have c := congrArg (fun n => q*n) hm
  simp only [Nat.mul_add] at c
  have t : minus a b q-(plus a b q+z) ≤ (p-q)*lastD a b p q w/q := by
    rw [Nat.le_div_iff_mul_le (by omega : 0<q), mul_comm _ q,Nat.mul_sub,Nat.mul_add]
    rw [mul_comm (den a b x z q) p] at u
    omega
  unfold first
  simp only [max_le_iff]
  refine ⟨⟨h.zp,by omega⟩,by omega,?_⟩
  split
  · next v =>
    have i := exact_low h.reverse ha v.1 (by have := v.2;omega)
    have f : den a b z x q=den a b x z q := by unfold den;dsimp;omega
    rw [f] at i
    apply Nat.div_le_of_le_mul
    exact le_trans (Nat.mul_le_mul_left _ (first_ok h)) i
  omega

theorem upper (ha : 193≤a) : z ≤ last a b p q w := by
  have hq := h.lo
  have l := live h
  have w₀ : z ≤ w*lastD a b p q w/q := by
    rw [Nat.le_div_iff_mul_le (by omega : 0<q),mul_comm z q]
    apply le_trans (least_bound h.pos h.wm)
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (last_ok h ha)
  have big : z ≤ min (width b-1) (w*lastD a b p q w/q) := le_min (by omega) w₀
  unfold last
  split
  · next high =>
    refine le_min big ?_
    rcases tight h high with v|e
    · have c := congrArg (fun n => q*n) (sum_den h)
      simp only [Nat.mul_add] at c
      have t := Nat.mul_le_mul_left (q+1-p) (last_ok h ha)
      rw [Nat.sub_mul,Nat.add_mul,one_mul] at t
      rw [Nat.sub_mul,one_mul] at v
      have u : z+plus a b q-minus a b q ≤ (q+1-p)*lastD a b p q w/q := by
        rw [Nat.le_div_iff_mul_le (by omega : 0<q),mul_comm _ q,Nat.mul_sub,Nat.mul_add]
        omega
      omega
    omega
  exact big

theorem narrow (hb : 193≤b) (hi : 14≤q) : p ≤ q := by
  have f : floorSum q=0 := by unfold floorSum;split <;> omega
  have pm := h.pm
  have wm := h.wm
  have s := h.sum
  have eq : p=least x z q (den a b x z q) := by omega
  have m : minus a b q ≤ plus a b q := by
    have j := Nat.mul_le_mul_left (2*b) hi
    have hq := h.hi
    simp [plus,minus,show ¬q≤13 by omega]
    omega
  have v := sum_den h
  rw [eq]
  exact least_le h.pos (by omega) (by have := h.zp;omega)
    (Nat.mul_le_mul_right q (by omega))

theorem checked {T : Board} (bounds : Bounds a b)
    (pass : entry T a b p q w = true) (high : ¬ cheap a p q w) :
    T.band a b p q w (first a b p q w) (last a b p q w) = true := by
  have n : needed a b p q w = true := by
    simp only [needed,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
      decide_eq_false_iff_not]
    exact ⟨⟨⟨required h, high⟩,(first_ok h).trans (last_ok h bounds.low)⟩,
      (lower h bounds.low).trans (upper h bounds.low)⟩
  simpa [entry,n] using pass

end E612.Odd.Cross.Strip.Slab
