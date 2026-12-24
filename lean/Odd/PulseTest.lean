import Odd.AdaptiveTest
import Odd.PulseCore

namespace E612.Odd.Pulse
open E612.Words E612.Odd.Adaptive
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {a : Spec} {i j b d x y k : ℕ}

def Sized (a : Spec) :=
  8 ≤ a.t ∧ a.t ≤ 9 ∧ a.e ≤ 100 ∧ a.budget ≤ 1000000 ∧
  ∀ k : Fin 36, a.credit (k.val+1) ≤ 1000000

instance (a : Spec) : Decidable (Sized a) := by unfold Sized; infer_instance

def permit (a : Spec) (i j b p q : ℕ) :=
  3*a.t*j ≤ 5696*q+a.e ∧ (p=36 ∨ 3*a.t*(i*q+j*p+b*min p q) ≤ 5696*(p*q)+a.e*(p+q))

def limits (a : Spec) (f : Fees) := ∀ p : ℕ, 1 ≤ p → p ≤ 36 → 0 ≤ f p ∧ f p ≤ a.budget

def Rule (a : Spec) (i j b : ℕ) (d : ℤ) (f g : Fees) :=
  33423 ≤ d ∧ d ≤ 131071 ∧ limits a g ∧
  ∀ p q : ℕ, 1 ≤ p → p ≤ 36 → 1 ≤ q → q < 36 → permit a i j b p q →
    f p - g q + a.credit q ≤ ((q:ℤ)-a.t)*d

theorem fees_le (ht : Sized a) (v : ℕ) (h : within a (lab v) = true) : limits a (fees v) := by
  intro p hp hp'
  unfold fees
  refine ⟨by omega,?_⟩
  by_cases e : p = 36
  · rw [e,show 36-1 = 35 by rfl,dig_cap]; norm_num
  have hh : p-1 < 35 := by omega
  unfold within at h
  rw [Nat.beq_eq] at h
  have := (flag_ge (Adaptive.small v) (Has.const 35 (a.budget+1))
    (fun z hz => by have := bound v (i:=z) (by omega); unfold H; omega)
    (fun _ _ => by have := ht.2.2.2.1; unfold H; omega) hh).not.mp (clear h hh)
  omega

theorem mask_flag (ht : Sized a) (hk : k < 1296) (hi : i ≤ 2848) (hj : j ≤ 2848) (hb : b ≤ 16)
    (hw : w k < 36) (hp : permit a i j b (u k) (w k)) : flag (valid a i j b) k := by
  have hL : ∀ a < 1296, w a*i + u a*j + min (u a) (w a)*b ≤ 262143 := by
    intro a ha
    have hu : u a ≤ 36 := by unfold u; omega
    have hw : w a ≤ 36 := by unfold w; omega
    have := Nat.mul_le_mul hw hi
    have := Nat.mul_le_mul hu hj
    have := Nat.mul_le_mul (show min (u a) (w a) ≤ 36 by omega) hb
    omega
  have ht₈ := ht.1
  have he := ht.2.2.1
  unfold valid F
  refine flag_and.mpr ⟨flag_and.mpr ⟨?_,?_⟩,?_⟩
  · apply (flag_ge (Has.const 1296 35) packed_Y (by intros; decide)
      (by intros; unfold w H; omega) hk).mpr
    omega
  · apply (flag_ge (tall 36 (fun k => (5696*(k+1)+a.e)/(3*a.t))) (Has.const 1296 j)
      (by
        intro m hm
        apply lt_of_le_of_lt (Nat.div_le_self _ _)
        unfold H
        omega) (by intros; unfold H; omega) hk).mpr
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm j]
    exact hp.1
  · have hy : ∀ m < 1296, ceiling a (u m) (w m) < H := by
      intro m hm
      have ha : u m ≤ 36 := by unfold u; omega
      have hb : w m ≤ 36 := by unfold w; omega
      have := Nat.mul_le_mul ha hb
      have := Nat.mul_le_mul he (show u m+w m ≤ 72 by omega)
      unfold ceiling H
      split
      · decide
      apply lt_of_le_of_lt (Nat.div_le_self _ _)
      omega
    apply (flag_ge (tiled (ceiling a))
      (((packed_Y.mul i).add (packed_X.mul j)).add ((tiled min).mul b)) hy
      (by intro m hm; have := hL m hm; unfold H; omega) hk).mpr
    unfold ceiling
    split
    · exact hL _ hk
    next ne =>
      rw [Nat.le_div_iff_mul_le (by omega),mul_comm _ (3*a.t),mul_comm (w k),mul_comm (u k) j,mul_comm _ b]
      exact hp.2.resolve_left ne

theorem test_rule (ht : Sized a) (hi : i ≤ 2848) (hj : j ≤ 2848) (hb : b ≤ 16)
    (h : edge a i j b d (lab x) (lab y) = true) :
    Rule a i j b d (fees x) (fees y) := by
  unfold edge at h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨hl,hd⟩,hg⟩,h⟩ := h
  refine ⟨by omega,by omega,fees_le ht y hg,?_⟩
  intro p q hp hp' hq hq' act
  let k := (q-1)*36+(p-1)
  have hk : k < 1296 := by unfold k; omega
  have ex : u k = p := by unfold u k; omega
  have ey : w k = q := by unfold w k; omega
  have ha := mask_flag ht hk hi hj hb (by omega) (by rw [ex,ey]; exact act)
  have z : ¬flag (ge 1296 (head (lab x) + Bn*(a.t*d) + grant a) (tail (lab y) + Y*d + Bn)) k := by
    intro e
    unfold Bn at *
    rw [Nat.and_assoc] at h
    exact clear h hk (flag_and.mpr ⟨ha,e⟩)
  have one : Has 1296 Bn (fun _ => 1) := by simpa only [Bn,mul_one] using Has.const 1296 1
  have hz := (flag_ge (((head_ok x).add (Has.const 1296 (a.t*d))).add
      (tall 36 (fun k => a.credit (k+1))))
    (((tail_ok y).add (packed_Y.mul d)).add one)
    (by
      intro m hm
      have := bound x (by omega : m%36 < 36)
      have := Nat.mul_le_mul ht.2.1 hd
      have hh : a.credit (m/36+1) ≤ 1000000 := ht.2.2.2.2 ⟨m/36,by omega⟩
      unfold H
      omega)
    (by
      intro m hm
      have := bound y (by omega : m/36 < 36)
      have := Nat.mul_le_mul (by unfold w; omega : w m ≤ 36) hd
      unfold H
      omega) hk).not.mp z
  rw [ey,show k/36+1=q from ey,show k%36=p-1 by unfold u at ex; omega,
    show k/36=q-1 by unfold w at ey; omega] at hz
  unfold fees
  rw [sub_mul]
  omega

end E612.Odd.Pulse
