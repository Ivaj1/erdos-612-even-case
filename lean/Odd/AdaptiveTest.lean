import Odd.AdaptivePack

namespace E612.Odd.Adaptive
open E612.Words
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {i j b d x y k : ℕ}

def permit (i j b p q : ℕ) :=
  27*j ≤ 5696*q ∧ (p=36 ∨ 27*(i*q+j*p+b*min p q) ≤ 5696*(p*q))

abbrev Fees := ℕ → ℤ

def limits (f : Fees) := ∀ p : ℕ, 1 ≤ p → p ≤ 36 → 0 ≤ f p ∧ f p ≤ 902421

def Rule (i j b : ℕ) (d : ℤ) (f g : Fees) :=
  33423 ≤ d ∧ d ≤ 131071 ∧ limits g ∧
  ∀ p q : ℕ, 1 ≤ p → p ≤ 36 → 1 ≤ q → q < 36 → permit i j b p q →
    f p - g q + (if q=9 then 0 else 1) ≤ ((q:ℤ)-9)*d

def fees (x : ℕ) : Fees := fun p => dig (lab x) (p-1)

theorem fees_le (v : ℕ) (h : ok (lab v) = true) : limits (fees v) := by
  intro p hp hp'
  unfold fees
  refine ⟨by omega,?_⟩
  by_cases e : p = 36
  · rw [e,show 36-1 = 35 by rfl,dig_cap]; norm_num
  have hh : p-1 < 35 := by omega
  unfold ok at h
  rw [Nat.beq_eq] at h
  have := (flag_ge (small v) (Has.const 35 902422)
    (fun z hz => by have := bound v (i:=z) (by omega); unfold H; omega)
    (fun _ _ => by decide) hh).not.mp (clear h hh)
  omega

theorem packed_X : Has 1296 X u := wide 36 (· + 1)
theorem packed_Y : Has 1296 Y w := tall 36 (· + 1)

theorem mask_flag (hk : k < 1296) (hi : i ≤ 2848) (hj : j ≤ 2848) (hb : b ≤ 16)
    (hw : w k < 36) (hp : permit i j b (u k) (w k)) : flag (allowed i j b) k := by
  have hL : ∀ a < 1296, w a*i + u a*j + min (u a) (w a)*b ≤ 262143 := by
    intro a ha
    have hu : u a ≤ 36 := by unfold u; omega
    have hw : w a ≤ 36 := by unfold w; omega
    have := Nat.mul_le_mul hw hi
    have := Nat.mul_le_mul hu hj
    have := Nat.mul_le_mul (show min (u a) (w a) ≤ 36 by omega) hb
    omega
  unfold allowed F
  refine flag_and.mpr ⟨flag_and.mpr ⟨?_,?_⟩,?_⟩
  · apply (flag_ge (Has.const 1296 35) packed_Y (by intros; decide)
      (by intros; unfold w H; omega) hk).mpr
    omega
  · apply (flag_ge (tall 36 (fun a => 5696*(a+1)/27)) (Has.const 1296 j)
      (by intro a ha; unfold H; omega) (by intros; unfold H; omega) hk).mpr
    have := hp.1
    unfold w at this
    omega
  · have hy : ∀ a < 1296, pairCap (u a) (w a) < H := by
      intro a ha
      have := Nat.mul_le_mul (by unfold u; omega : u a ≤ 36) (by unfold w; omega : w a ≤ 36)
      unfold pairCap H
      split <;> omega
    apply (flag_ge (tiled pairCap)
      (((packed_Y.mul i).add (packed_X.mul j)).add ((tiled min).mul b)) hy
      (by intro a ha; have := hL a ha; unfold H; omega) hk).mpr
    unfold pairCap
    split
    · exact hL _ hk
    next he =>
      have h := hp.2.resolve_left he
      rw [mul_comm (w k),mul_comm (u k) j,mul_comm _ b]
      omega

theorem test_rule (hi : i ≤ 2848) (hj : j ≤ 2848) (hb : b ≤ 16)
    (h : test i j b d (lab x) (lab y) = true) :
    Rule i j b d (fees x) (fees y) := by
  unfold test at h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨hl,hd⟩,hg⟩,h⟩ := h
  refine ⟨by omega,by omega,fees_le y hg,?_⟩
  intro p q hp hp' hq hq' act
  let k := (q-1)*36+(p-1)
  have hk : k < 1296 := by unfold k; omega
  have ex : u k = p := by unfold u k; omega
  have ey : w k = q := by unfold w k; omega
  have a := mask_flag hk hi hj hb (by omega) (by rw [ex,ey]; exact act)
  have z : ¬flag (ge 1296 (head (lab x) + Bn*(9*d)) (tail (lab y) + Y*d + bonus)) k := by
    intro e
    unfold Bn at *
    rw [Nat.and_assoc] at h
    exact clear h hk (flag_and.mpr ⟨a,e⟩)
  have hz := (flag_ge ((head_ok x).add (Has.const 1296 (9*d)))
    (((tail_ok y).add (packed_Y.mul d)).add
      (tall 36 (fun a => if a+1 = 9 then 1 else 0)))
    (by intro m hm; have := bound x (by omega : m%36 < 36); unfold H; omega)
    (by
      intro m hm
      have := bound y (by omega : m/36 < 36)
      have := Nat.mul_le_mul (by unfold w; omega : w m ≤ 36) hd
      unfold H
      split <;> omega) hk).not.mp z
  rw [ey,show k/36+1=q from ey,show k%36=p-1 by unfold u at ex; omega,
    show k/36=q-1 by unfold w at ey; omega] at hz
  unfold fees
  rw [sub_mul]
  split_ifs at * <;> omega

end E612.Odd.Adaptive
