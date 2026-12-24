import Odd.States
import Odd.Bound

/-! Two small multipliers for every clique size, proved without any lookup tables. -/
namespace E612.Odd
open Finset
variable {r t k : ℕ}

def debt (t k c e u : ℕ) :=
  if t = 1 then 0 else
  if u = 1 then (if 2*k ≤ e+1 then 2 else 1)
  else if (u = 2 ∧ 4*k ≤ c+2*e) ∨ (u = 3 ∧ 2*k ≤ c+1 ∧ 6*k+3 ≤ 2*c+3*e)
    then 1 else 0

theorem debt_le (t k c e u : ℕ) : debt t k c e u ≤ 2 := by
  unfold debt; split_ifs <;> omega

theorem first_debt (ht : 0 < t) (ht' : t ≤ 2) {c e u : ℕ} (hu : 1 ≤ u) :
    t ≤ debt t k c e u + u := by unfold debt; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
theorem step_debt (ht : 0 < t) (ht' : t ≤ 2)
    {c e f s v u w : ℕ} (hu : 1 ≤ u) (hw : 1 ≤ w) (hc : 1 ≤ c)
    (heq : t = 2 → c+e+f+2 = 3*k+w)
    (hu' : c ≤ s*u) (hw' : e ≤ v*w)
    (pair : c+e+s*(w-u)+v*(u-w) ≤ k*max u w) :
    debt t k c e u + t ≤ debt t k e f w + w := by
  by_cases h : t = 1
  · simp [debt,h]; omega
  have eq : t = 2 := by omega
  have hf := heq eq
  subst t
  by_cases h₁ : 4 ≤ w
  · have := debt_le 2 k c e u; omega
  by_cases h₂ : 4 ≤ u
  · have := first_debt (k:=k) (c:=e) (e:=f) (by decide : 0 < 2) le_rfl hw
    have h0 : debt 2 k c e u = 0 := by unfold debt; split_ifs <;> omega
    omega
  interval_cases u <;> interval_cases w <;>
    norm_num [debt] at hu' hw' pair ⊢ <;> split_ifs <;> omega

theorem from_count (hr : 2 ≤ r) (ht : 0 < t)
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = t*(3*r-1) →
      r*t*G.diam ≤ Fintype.card V + r*t) : Claim r (t*(3*r-1)) := by
  refine ⟨1,?_⟩
  intro V _ G _ hc hcl hδ
  have hp : (0:ℝ) < ↑(r*t : ℕ) := by exact_mod_cast (Nat.mul_pos (by omega : 0 < r) ht)
  rw [factor hr ht,← sub_le_iff_le_add,le_div_iff₀ hp,sub_mul,one_mul,sub_le_iff_le_add,mul_comm]
  exact_mod_cast h V G hc hcl hδ

theorem via_table {T : Table} (hr : 2 ≤ r) (ht : 0 < t) (ok : T.Checked)
    (hk : T.k = 2*r) (hd : T.d = t*(3*r-1)) (hh : T.h = 2*t) :
    Claim r (t*(3*r-1)) := by
  apply from_count hr ht
  intro V _ H _ hc hcl hδ
  rw [← hd] at hδ
  rw [← hk] at hcl
  obtain ⟨n,s,h₁,hn,hl,hS,hP⟩ := exists_layers_first H hc hcl
    (fun v => hδ ▸ H.minDegree_le_degree v)
  have hp : 2 ≤ 2*(r*t) := by have := Nat.mul_pos (by omega : 0 < r) ht; omega
  have eq : 2*T.d + T.h = 3*(2*(r*t)) := by
    rw [hd,hh]
    have e := congrArg (fun i => t*i) (Nat.sub_add_cancel (show 1 ≤ 3*r by omega))
    nlinarith
  have h := Table.sequence ok hp eq n s H.diam h₁ hl hS hP
  rw [Nat.mul_succ, Nat.mul_assoc] at h
  omega

theorem small (hr : 2 ≤ r) (ht : 0 < t) (ht' : t ≤ 2) : Claim r (t*(3*r-1)) := by
  apply from_count hr ht
  intro V _ H _ hc hcl hδ
  obtain ⟨n,s,_,hn,hl,hS,hP⟩ := exists_layers_first H hc hcl
    (fun v => hδ ▸ H.minDegree_le_degree v)
  have pos : ∀ i ≤ H.diam, 1 ≤ n i := fun i hi => (hl i hi).1.trans (hl i hi).2.2
  generalize H.diam = D at *
  cases D with
  | zero => simp
  | succ L =>
    let d := t*(3*r-1)
    let A := fun i => n i + n (i+1) + n (i+2)
    let u := fun i => A i - d
    let q := fun i => debt t (2*r) (n (i+1)) (n (i+2)) (u i)
    have hu : ∀ i < L, 1 ≤ u i ∧ A i = d + u i ∧ n (i+1) ≤ s (i+1)*u i := by
      intro i hi
      exact E612.Table.excess (hl (i+1) (by omega)).1 (pos _ (by omega)) (hS i)
    have bal : d+t = 3*(r*t) := by
      unfold d
      have e := congrArg (fun i => t*i) (Nat.sub_add_cancel (show 1 ≤ 3*r by omega))
      nlinarith
    have pref : ∀ i < L, 3*(r*t)*(i+1) ≤ (∑ j ∈ range (i+1), A j) + q i := by
      intro i
      induction i with
      | zero =>
        intro hi
        obtain ⟨h,eq,_⟩ := hu 0 hi
        have h₀ : t ≤ q 0 + u 0 := first_debt ht ht' h
        rw [sum_range_succ,sum_range_zero,zero_add,Nat.mul_one]
        omega
      | succ i ih =>
        intro hi
        obtain ⟨ha,ea,sa⟩ := hu i (by omega)
        obtain ⟨hb,eb,sb⟩ := hu (i+1) hi
        have pair := E612.Table.joint (hl (i+1) (by omega)).1 (hl (i+2) (by omega)).1 ea eb (hP i)
        have eq : t = 2 → A (i+1) + 2 = 3*(2*r) + u (i+1) := by
          intro e; rw [eb]; unfold d; rw [e]; omega
        have step : q i + t ≤ q (i+1) + u (i+1) :=
          step_debt ht ht' ha hb (pos _ (by omega)) eq sa sb pair
        have := ih (by omega)
        rw [sum_range_succ _ (i+1),Nat.mul_succ _ (i+1)]
        omega
    have total : 3*(r*t)*L ≤ (∑ j ∈ range L, A j) + 2 := by
      cases L with
      | zero => simp
      | succ i =>
        exact (pref i (by omega)).trans (Nat.add_le_add_left (debt_le _ _ _ _ _) _)
    have sum := Table.triple_sum n L
    have := pos 0 (by omega)
    unfold A at total
    rw [Nat.mul_assoc] at total
    rw [Nat.mul_succ]
    change (∑ i ∈ range (L+2), n i) ≤ Fintype.card V at hn
    omega
end E612.Odd
