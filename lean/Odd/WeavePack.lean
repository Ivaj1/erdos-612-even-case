import Odd.WeaveFlex
import Odd.PrismPack

/-! Each comparison is reduced on whole numbers. Prove the exact conclusions
for one lane, including the 36th source value and disabled lanes. -/
namespace E612.Odd.Weave
open E612.Words Adaptive
open Joint (Spec Sized permit)
open Prism (col columns bound_at)
set_option maxHeartbeats 2500000

variable {a : Spec} {i j k b p q n x y z : ℕ} {d : Data}

def offer (x q : ℕ) := dig (src x) (q-1)
def room (d : Data) (x q : ℕ) := dig (extra d x) (q-1)

theorem incoming (sz : Sized a) (hi : i ≤ 2848) (hj : j ≤ 2848) (hb : b ≤ 16)
    (h : source a i j b x y = true) (hp : 1 ≤ p) (hp' : p ≤ 36)
    (hq : 1 ≤ q) (hq' : q < 36) (act : permit a i j b p q) :
    fees x p ≤ offer y q := by
  let k := (q-1)*36+(p-1)
  have hk : k < 1296 := by unfold k; omega
  have ex : u k = p := by unfold u k; omega
  have ey : w k = q := by unfold w k; omega
  have ha := Joint.mask_flag sz hk hi hj hb (by omega) (by rw [ex,ey]; exact act)
  unfold source at h
  rw [Nat.beq_eq] at h
  have hn : ¬flag (ge 1296 (head (lab x)) (tail (src y)+Bn)) k := by
    intro e
    unfold Bn at *
    rw [Nat.and_assoc] at h
    exact clear h hk (flag_and.mpr ⟨ha,e⟩)
  have one : Has 1296 Bn (fun _ => 1) := by simpa only [Bn,mul_one] using Has.const 1296 1
  have hh := (flag_ge (head_ok x) ((tail_ok (y >>> 840)).add one)
    (by intro m _; have := bound x (by omega : m%36 < 36); unfold H; omega)
    (by intro m hm; have := bound (y >>> 840) (by omega : m/36 < 36); unfold H;omega) hk).not.mp hn
  rw [show k%36=p-1 by unfold u at ex; omega,show k/36=q-1 by unfold w at ey;omega] at hh
  unfold offer src fees
  omega

theorem rise_bound (x : ℕ) : rise x ≤ 131071 := by unfold rise; omega

theorem active_on (hn : n < 35) (act : j ≤ Joint.single a (n+1))
    (hj : j ≤ 2848) : flag (active a j) n := by
  refine flag_and.mpr ⟨flag_mask hn,?_⟩
  apply (flag_ge (columns (fun w => min 262143 (Joint.single a w))) (Has.const 35 j)
    (by intros; unfold H;omega) (by intros; unfold H;omega) hn).mpr
  omega

theorem room_ok (d : Data) (x : ℕ) : Has 35 (extra d x) (dig (extra d x)) := by
  unfold extra
  split
  · exact pack_dig (by exact Nat.pow_pos bpos)
  · exact has_cut _ _ (by decide)

theorem tiny (d : Data) (x : ℕ) (hn : n < 35) : dig (extra d x) n ≤ 4095 := by
  unfold extra
  split
  · simp [dig_eq]
  · exact cut_le _ (by decide) hn

theorem cost_eq (a q x : ℕ) :
    ((q:ℤ)-a)*(x:ℤ) = ↑((q-a)*x) - ↑((a-q)*x) := by
  rw [Nat.cast_mul,Nat.cast_mul,← sub_mul]
  congr 1
  omega

namespace Rated

def Sound (a : Rates) := Sized a.s ∧ radius a ≤ 340 ∧
  ∀ k : Fin 35, a.credit (k.val+1) ≤ 1000000
instance (a : Rates) : Decidable (Sound a) := by unfold Sound; infer_instance

theorem local_ok {g : Rates} (sz : Sound g) (hj : j ≤ 2848) (chk : inside g d j x = true)
    (hq : 1 ≤ q) (hq' : q < 36) (act : j ≤ Joint.single g.s q) :
    Joint.limits g.s (fees x) ∧
    (offer x q:ℤ) + g.credit q + room d x q ≤ fees x q + ((q:ℤ)-g.s.t)*rise x := by
  simp only [inside,Bool.and_eq_true,Nat.beq_eq] at chk
  refine ⟨Joint.fees_le sz.1 _ chk.1,?_⟩
  have hn : q-1 < 35 := by omega
  have use := active_on (a:=g.s) hn (by rwa [Nat.sub_add_cancel hq]) hj
  have hr := rise_bound x
  have hv := bound_at ((((Adaptive.small (x >>> 840)).add (columns g.credit)).add (room_ok d x)).add
      ((columns fun w => g.s.t-w).mul (rise x)))
    (((Adaptive.small x).add ((columns fun w => w-g.s.t).mul (rise x))).add (Has.const 35 1))
    (by
      intro m hm
      have h₁ := bound (x >>> 840) (by omega : m < 36)
      have h₂ := tiny d x hm
      have h₃ : g.credit (m+1) ≤ 1000000 := sz.2.2 ⟨m,by omega⟩
      have h₄ := Nat.mul_le_mul (by have := sz.1.2.1; omega : g.s.t-(m+1) ≤ 9) hr
      unfold H; omega)
    (by
      intro m hm
      have h₁ := bound x (by omega : m < 36)
      have h₂ := Nat.mul_le_mul (by omega : m+1-g.s.t ≤ 35) hr
      unfold H; omega)
    hn use chk.2
  rw [Nat.sub_add_cancel hq] at hv
  rw [cost_eq]
  unfold offer src room fees
  omega
end Rated
end E612.Odd.Weave
