import Odd.GridStep

/-! Telescope the grid potential over the ordinary BFS layers. It is
uniformly bounded at each fixed rank. -/
namespace E612.Odd.Grid
open Finset

def allowance (r : ℕ) := (27*r+30)*65535 + 111*15240

theorem convex {m u v w a b c : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eq : u+v+w=m)
    (ha : 0 ≤ a ∧ a ≤ 65535) (hb : 0 ≤ b ∧ b ≤ 65535) (hc : 0 ≤ c ∧ c ≤ 65535) :
    0 ≤ u*a+v*b+w*c ∧ u*a+v*b+w*c ≤ m*65535 := by
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg hu ha.1) (mul_nonneg hv hb.1)) (mul_nonneg hw hc.1)
  · rw [← eq,add_mul,add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha.2 hu)
      (mul_le_mul_of_nonneg_left hb.2 hv)) (mul_le_mul_of_nonneg_left hc.2 hw)

theorem bounded (T : Mesh) (r c e u : ℕ) : 0 ≤ debt T r c e u ∧ debt T r c e u ≤ allowance r := by
  have m : 0 < unit r := by unfold unit; omega
  have hy := rem m (pos c)
  have hz := rem m (pos e)
  have hv : 0 ≤ height T.P (unit r) (pos c) (pos e) ∧
      height T.P (unit r) (pos c) (pos e) ≤ unit r*65535 := by
    unfold height patch
    split <;> exact convex (by omega) (by omega) (by omega) (by omega)
      (T.P_bounds _ _) (T.P_bounds _ _) (T.P_bounds _ _)
  have := T.g_bounds (pos c/unit r) (idx (unit r) (pos c) (pos e)) (min 8 (u:ℤ))
  unfold debt allowance
  have e₀ : unit r = 27*(r:ℤ)+30 := rfl
  omega

set_option maxHeartbeats 2000000 in
theorem claim {T : Mesh} {r : ℕ} (ok : T.Checked) (hr : 16 ≤ r) :
    Claim r (3*(3*r-1)) := by
  let B := allowance r + 3 + r*3
  have count : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = 3*(3*r-1) →
      r*3*G.diam ≤ Fintype.card V + B := by
    intro V _ H _ hc hcl hδ
    obtain ⟨n,s,_,hn,hl,hS,hP⟩ := exists_layers_first H hc hcl
      (fun v => hδ ▸ H.minDegree_le_degree v)
    have positive : ∀ i ≤ H.diam, 1 ≤ n i := fun i hi => (hl i hi).1.trans (hl i hi).2.2
    generalize H.diam = D at *
    cases D with
    | zero => simp
    | succ L =>
      let d := 3*(3*r-1)
      let A := fun i => n i + n (i+1) + n (i+2)
      let u := fun i => A i - d
      let q := fun i => debt T r (n (i+1)) (n (i+2)) (u i)
      have hu : ∀ i < L, 1 ≤ u i ∧ A i = d + u i ∧ n (i+1) ≤ s (i+1)*u i := by
        intro i hi
        exact E612.Table.excess (hl (i+1) (by omega)).1 (positive _ (by omega)) (hS i)
      have bal : d+3 = 3*(r*3) := by unfold d; omega
      have pref : ∀ i < L, 111*4096*(↑(3*(r*3)*(i+1) : ℕ):ℤ) ≤
          111*4096*(↑(∑ j ∈ range (i+1), A j):ℤ) + q i + 111*4096*3 := by
        intro i
        induction i with
        | zero =>
          intro hi
          have := (hu 0 hi).2.1
          have hq : 0 ≤ q 0 := (bounded _ _ _ _ _).1
          rw [sum_range_succ,sum_range_zero,zero_add,Nat.mul_one]
          omega
        | succ i ih =>
          intro hi
          obtain ⟨ha,ea,sa⟩ := hu i (by omega)
          obtain ⟨hb,eb,sb⟩ := hu (i+1) hi
          have hi' := hl (i+1) (by omega)
          have hj' := hl (i+2) (by omega)
          have pair := E612.Table.joint hi'.1 hj'.1 ea eb (hP i)
          have inc : q i + 111*4096*3 ≤ q (i+1) + 111*4096*(↑(u (i+1)) : ℤ) :=
            step ok hr (positive _ (by omega)) (positive _ (by omega)) (positive _ (by omega))
              ha hb (sb.trans (Nat.mul_le_mul_right _ hj'.2.1)) (weighted sa sb pair) eb
          have := ih (by omega)
          rw [sum_range_succ _ (i+1),Nat.mul_succ _ (i+1)]
          omega
      have total : 3*(r*3)*L ≤ (∑ j ∈ range L, A j) + allowance r + 3 := by
        cases L with
        | zero => simp
        | succ i =>
          have hq : q i ≤ allowance r := (bounded _ _ _ _ _).2
          have := pref i (by omega)
          omega
      have sum := Table.triple_sum n L
      change (∑ i ∈ range (L+2), n i) ≤ Fintype.card V at hn
      unfold A at total
      rw [Nat.mul_assoc] at total
      rw [Nat.mul_succ]
      unfold B
      omega
  have hp : (0:ℝ) < ↑(r*3:ℕ) := by exact_mod_cast (show 0 < r*3 by omega)
  refine ⟨(B:ℝ)/↑(r*3:ℕ),?_⟩
  intro V _ H _ hc hcl hδ
  rw [factor (by omega : 2 ≤ r) (by decide : 0 < 3),← add_div,le_div_iff₀ hp,mul_comm]
  exact_mod_cast count V H hc hcl hδ

end E612.Odd.Grid
