import Odd.LoopEnergy

/-! For a full tour of a residue class, the largest possible upward
excursion is bounded by the sum of the upward parts of its increments. -/
namespace E612.Odd.Flux
open Scalar Finset
variable {r t d s : ℕ} {a u : ℕ → ℕ}

def stripe (s i : ℕ) (f : ℕ → ℕ) := ∑ j ∈ range s, f (i+3*j)
def debt (t s i : ℕ) (u : ℕ → ℕ) := stripe s i (neg t u)
def credit (t s i : ℕ) (u : ℕ → ℕ) := stripe s i (pos t u)

theorem three_stripes {f : ℕ → ℕ} (per : Function.Periodic f (3*s)) (i : ℕ) :
    stripe s i f + stripe s (i+1) f + stripe s (i+2) f = ∑ j ∈ range (3*s), f j := by
  have e := three f s i
  rw [rotate_total f per i,sum_add_distrib,sum_add_distrib] at e
  unfold stripe
  simpa only [show ∀ j,i+3*j+1=i+1+3*j by intro j;omega,
    show ∀ j,i+3*j+2=i+2+3*j by intro j;omega] using e

theorem buckets (h : Word (2*r) d (3*s) a u) (t i) :
    (debt t s i u:ℚ)+debt t s (i+1) u+debt t s (i+2) u = mass t (3*s) u := by
  have per : Function.Periodic (neg t u) (3*s) := fun j => by unfold neg;rw [h.pu j]
  unfold mass debt
  exact_mod_cast three_stripes per i

theorem phase (h : Word (2*r) d (3*s) a u) (hr : 2 ≤ r) (hd : d=t*(3*r-1)) (i) :
    (debt t s (i+1) u:ℚ)-(credit t s (i+1) u:ℚ) = shortfall r t (3*s) a := by
  have eq : (∑ j ∈ range (3*s), (a j:ℚ)) =
      s*(d:ℚ)+∑ j ∈ range s, (u (i+3*j+1):ℚ) := by exact_mod_cast h.orbit i
  have e := sum_congr (s₁:=range s) rfl fun j _ => vel t u (i+3*j+1)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_sub_distrib] at e
  simp only [show ∀ j,i+3*j+1=i+1+3*j by intro j;omega] at e eq
  unfold debt credit stripe shortfall
  push_cast
  linarith only [eq,e,congrArg (fun v : ℚ => s*v) (balance hr hd)]

theorem turn {f : ℕ → ℕ} (per : Function.Periodic f (3*s)) (i j) :
    stripe s (i+3*j) f = stripe s i f := by
  have rep : Function.Periodic (fun k => f (i+3*k)) s := by
    intro k
    dsimp
    rw [Nat.mul_add,← add_assoc,per _]
  have e := rotate_total _ rep j
  unfold stripe
  simpa only [Nat.mul_add,← add_assoc] using e

theorem climb (h : Word (2*r) d (3*s) a u) (t i j) :
    a (i+3*j) ≤ a i + stripe j (i+1) (neg t u) + stripe j (i+2) (pos t u) := by
  induction j with
  | zero => simp [stripe]
  | succ j ih =>
    unfold stripe at *
    rw [sum_range_succ,sum_range_succ,Nat.mul_succ,← add_assoc]
    have e := h.drift (i+3*j)
    unfold neg pos at ih ⊢
    rw [show i+1+3*j=i+3*j+1 by omega,show i+2+3*j=i+3*j+2 by omega]
    omega

theorem peak (h : Word (2*r) d (3*s) a u) (t i) :
    ∃ M : ℕ, a i ≤ M ∧ ∀ j < s, a (i+3*j) ≤ M ∧
        M ≤ a (i+3*j)+debt t s (i+1) u+credit t s (i+2) u := by
  have sp : 0 < s := by have := h.pos;omega
  obtain ⟨k,hk,hm⟩ := exists_max_image (range s) (fun j => a (i+3*j))
    ⟨0,mem_range.mpr sp⟩
  refine ⟨a (i+3*k),by simpa using hm 0 (mem_range.mpr sp),?_⟩
  intro j hj
  refine ⟨hm j (mem_range.mpr hj),?_⟩
  have hneg : Function.Periodic (neg t u) (3*s) := fun l => by unfold neg;rw [h.pu l]
  have hpos : Function.Periodic (pos t u) (3*s) := fun l => by unfold pos;rw [h.pu l]
  have go (l) (hl : l ≤ s) : a (i+3*j+3*l) ≤
      a (i+3*j)+debt t s (i+1) u+credit t s (i+2) u := by
    have mono (f k) : stripe l k f ≤ stripe s k f :=
      sum_le_sum_of_subset (range_mono hl)
    unfold credit debt
    rw [← turn hneg _ j,← turn hpos _ j,show i+1+3*j=i+3*j+1 by omega,
      show i+2+3*j=i+3*j+2 by omega]
    exact (climb h t (i+3*j) l).trans (Nat.add_le_add
      (Nat.add_le_add_left (mono _ _) _) (mono _ _))
  have := mem_range.mp hk
  by_cases e : j ≤ k
  · simpa only [show i+3*j+3*(k-j)=i+3*k by omega] using go (k-j) (by omega)
  simpa only [show i+3*j+3*(k+s-j)=i+3*k+3*s by omega,h.pa _] using go (k+s-j) (by omega)

end E612.Odd.Flux
