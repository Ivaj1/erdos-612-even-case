import Odd.RouteTail
import Odd.Ramp

/-! Correctness of the packed period check, including closure of the cycle. -/
namespace E612.Odd.Ramp
open Stroke
set_option maxHeartbeats 2400000

theorem traverse {r d v s x n m q a c z : ℕ} {b : Tile}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hs' : s ≤ r) (hq : 1 ≤ q) (hm : 1 ≤ m) (hx : 1 ≤ x)
    (fit : EndFits r d s q x (x+m*(q-1))) (bp : b.size=c) (bg : b.groups≤r)
    (h : scan r d v s x n a c z = true) :
    Start (2*r) d b a ⟨x+m*(q-1),q⟩ s (3*(n+m)) (n*(d+v)+m*(d+q)) := by
  induction n generalizing a c z b with
  | zero =>
    simp only [scan,Bool.and_eq_true,Nat.beq_eq] at h
    rw [h.1,Nat.zero_add,Nat.zero_mul,Nat.zero_add]
    exact constant_tail hr hs hs' hq hm hx (bp.trans h.2) (by omega) fit
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    obtain ⟨st,h⟩ := h
    let i := z%1024
    let j := (z >>> 10)%1024
    let y := d+v-a-(c+j)
    simp only [step,Bool.and_eq_true,Nat.ble_eq,cells] at st
    change (((((((((i+1 ≤ v ∧ j+1 ≤ v) ∧ i ≤ a) ∧ v-j ≤ a) ∧ v-i ≤ c+j) ∧
      a+(c+j) ≤ d) ∧ cd a (v-j) ≤ r) ∧ cd (c+j) (v-i) ≤ r) ∧
      cd a (v-j) + cd y v ≤ 2*r) ∧ cd y v + cd (c+j) (v-i) ≤ 2*r) at st
    have hg : cd (c+j) (v-i) ≤ r := by omega
    have tail := ih (b:=⟨c+j,v-i⟩) rfl hg h
    rw [show 3*(n+1+m)=3*(n+m)+3 by omega, Nat.succ_mul n, Nat.add_assoc (n*(d+v)), Nat.add_left_comm (n*(d+v))]
    apply Stroke.prepend (u:=v-j) (x:=y) hr (by omega) (by omega) (by omega)
      (by omega) (by unfold y; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) _ _ _ tail.line
    all_goals unfold y; omega

theorem checked {r t s x v q n m z : ℕ} (h : check r t s x v q n m z = true) :
    ¬Claim r (t*(3*r-1)) := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr,ht⟩,hs⟩,hs'⟩,hx⟩,hx'⟩,hq⟩,hm⟩,f₁⟩,f₂⟩,f₃⟩,f₄⟩,hw⟩,loss⟩,h⟩ := h
  have route := traverse (b:=seam s) hr hs hs' hq hm hx ⟨f₁,f₂,f₃,f₄⟩ rfl
    (by simpa using hs') h
  apply endpoint hr ht rfl route (by omega) hs (by omega) hx' _ loss
  have g := ceil_le hq f₃
  refine ⟨Nat.zero_lt_one, hs, ?_, hw⟩
  rw [seam_groups]
  change cd (x+m*(q-1)) q+s ≤ 2*r
  omega

theorem sound {r t z : ℕ} (h : data r t z = true) : ¬Claim r (t*(3*r-1)) :=
  checked h

end E612.Odd.Ramp
