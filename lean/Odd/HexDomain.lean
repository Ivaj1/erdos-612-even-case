import Odd.HexGrid

/-! The integer hexagon a+b+g=0 with all coordinates in [-R,R].
The same sum may be taken by rows in either direction or rotated. -/
namespace E612.Odd.Hex
open Finset
set_option maxHeartbeats 2000000

def band (R : ℕ) := Icc (-(R:ℤ)) R
def domain (R : ℕ) : Finset (ℤ × ℤ) :=
  (band R ×ˢ band R).filter fun p => -p.1-p.2 ∈ band R
def lo (R : ℕ) (b : ℤ) := max (-(R:ℤ)) (-b-R)
def hi (R : ℕ) (b : ℤ) := min (R:ℤ) (-b+R)
def size (R : ℕ) (b : ℤ) := (hi R b+1-lo R b).toNat
def run (R : ℕ) (b : ℤ) (d : Bool) (i : ℕ) :=
  if d then lo R b+i else hi R b-i

theorem size_bounds {R : ℕ} {b : ℤ} (hb : b ∈ band R) :
    R+1 ≤ size R b ∧ size R b ≤ 2*R+1 := by
  simp only [band,mem_Icc] at hb
  unfold size hi lo
  omega

theorem run_bounds {R : ℕ} {b : ℤ} (_hb : b ∈ band R) {d : Bool} {i : ℕ}
    (hi' : i < size R b) : run R b d i ∈ band R ∧ -b-run R b d i ∈ band R := by
  simp only [band,mem_Icc]
  unfold size hi lo at hi'
  unfold run hi lo
  split <;> omega

theorem run_sum {R : ℕ} {b : ℤ} (hb : b ∈ band R) (d : Bool) (f : ℤ → ℤ) :
    ∑ g ∈ (band R).filter (fun g => -b-g ∈ band R), f g =
    ∑ i ∈ range (size R b), f (run R b d i) := by
  symm
  apply sum_bij (fun i _ => run R b d i)
  · intro i hi'
    exact mem_filter.mpr (run_bounds hb (mem_range.mp hi'))
  · intro i _ j _ e
    unfold run at e
    split at e <;> omega
  · intro g hg
    simp only [mem_filter,band,mem_Icc] at hg
    refine ⟨if d then (g-lo R b).toNat else (hi R b-g).toNat,?_,?_⟩
    · rw [mem_range]
      unfold size hi lo
      split <;> omega
    unfold run hi lo
    split <;> omega
  · intros; rfl

theorem rows (R : ℕ) (d : Bool) (f : ℤ × ℤ → ℤ) :
    ∑ p ∈ domain R, f p =
    ∑ b ∈ band R, ∑ i ∈ range (size R b), f (b,run R b d i) := by
  rw [domain,sum_filter,sum_product]
  refine sum_congr rfl ?_
  intro b hb
  simpa only [sum_filter] using run_sum hb d (fun g => f (b,g))

theorem cycle (R : ℕ) (f : ℤ → ℤ → ℤ) :
    ∑ p ∈ domain R, f (-p.1-p.2) p.1 = ∑ p ∈ domain R, f p.1 p.2 := by
  apply sum_bij (fun p _ => (-p.1-p.2,p.1))
  · intro p hp
    simp only [domain,mem_filter,mem_product,band,mem_Icc] at hp ⊢
    omega
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · rintro ⟨x,y⟩ h
    refine ⟨(y,-x-y),?_,?_⟩
    · simp only [domain,mem_filter,mem_product,band,mem_Icc] at h ⊢
      omega
    simp only [Prod.mk.injEq]
    ring_nf; simp
  · intros; rfl

theorem row_count (R : ℕ) : ((band R).card:ℤ) = 2*R+1 := by
  rw [band,Int.card_Icc]; omega

private theorem series (n : ℕ) :
    2*(∑ i ∈ range n, (i:ℤ)) = n*((n:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith only [ih]

theorem count (R : ℕ) : ((domain R).card:ℤ) = 3*(R:ℤ)*R+3*R+1 := by
  have h := rows R true (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at h
  rw [h]
  have h₀ : (0:ℤ) ∈ band R := by simp [band]
  have e := run_sum h₀ true (fun b => (size R b:ℤ))
  have eq : (band R).filter (fun g => -(0:ℤ)-g ∈ band R) = band R := by
    ext; simp only [band,mem_Icc,mem_filter]; omega
  rw [eq,show size R 0=R+(R+1) by unfold size hi lo;omega,sum_range_add] at e
  rw [e]
  have e₁ : ∀ i ∈ range R, (size R (run R 0 true i):ℤ) = R+1+(i:ℤ) := by
    intro i hi'
    rw [mem_range] at hi'
    simp only [size,hi,lo,run,ite_true]
    omega
  have e₂ : ∀ i ∈ range (R+1), (size R (run R 0 true (R+i)):ℤ) = 2*R+1-(i:ℤ) := by
    intro i hi'
    rw [mem_range] at hi'
    simp only [size,hi,lo,run,ite_true]
    omega
  rw [sum_congr rfl e₁,sum_congr rfl e₂,sum_add_distrib,sum_sub_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul]
  have a := series R
  have b := series (R+1)
  push_cast at b ⊢
  linarith

end E612.Odd.Hex
