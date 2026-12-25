import Odd.WaveWord

/-! A local obstruction to paying each light pair from its flanks. -/
namespace E612.Odd.Discharge.Wave
open Scalar Finset

variable {m t R d r A X Y P i : ℕ} {a u : ℕ → ℕ}

noncomputable def groupCost (r d : ℕ) (a u : ℕ → ℕ) (i : ℕ) :=
  charge r d a u i + charge r d a u (i+1) + charge r d a u (i+2)

set_option maxHeartbeats 1200000 in
theorem exact_cost (hP : 0 < P) (hd : d+t=3*r*t) (eq : A+X+Y=d+1)
    (a₀ : a i=A) (a₁ : a (i+1)=X) (a₂ : a (i+2)=Y) (a₃ : a (i+3)=A)
    (u₀ : u i=P) (u₁ : u (i+1)=1) (u₂ : u (i+2)=1) (u₃ : u (i+3)=P) :
    groupCost r d a u i = 2*(r:ℚ)^2*(P+2-3*(t:ℚ)) + 2*r*((t:ℚ)+2) -
      2*((X:ℚ)+Y) - 2*A/(P:ℚ) := by
  have s : (A:ℚ)+X+Y=d+1 := by exact_mod_cast eq
  have z : (d:ℚ)+t=3*r*(t:ℚ) := by exact_mod_cast hd
  have p : 0 < (P:ℚ) := by exact_mod_cast hP
  simp only [groupCost,charge,square,loss,gap,weight,
    show i+1+1=i+2 by omega,show i+2+1=i+3 by omega,
    a₀,a₁,a₂,a₃,u₀,u₁,u₂,u₃,Nat.cast_one,div_one]
  rw [show (A:ℚ)=d+1-X-Y by linarith only [s],
      show (d:ℚ)=3*r*(t:ℚ)-t by linarith only [z]]
  field_simp
  ring

theorem shortfall (hr : 17 ≤ r) (ht : 5 ≤ t) (top : t ≤ 9) (X Y A : ℕ) :
    2*(r:ℚ)^2*((↑(2*t):ℚ)+2-3*(t:ℚ)) + 2*r*((t:ℚ)+2) -
      2*((X:ℚ)+Y) - 2*A/(↑(2*t):ℚ) < 0 := by
  have r0 : (17:ℚ) ≤ r := by exact_mod_cast hr
  have t0 : (5:ℚ) ≤ t := by exact_mod_cast ht
  have t1 : (t:ℚ) ≤ 9 := by exact_mod_cast top
  have rr : 0 < (r:ℚ) := by linarith
  have key : (r:ℚ)*((t:ℚ)-2) > t+2 := by
    linarith only [t1,mul_le_mul r0 (show (3:ℚ) ≤ (t:ℚ)-2 by linarith)
      (by norm_num) rr.le]
  push_cast
  linarith only [mul_lt_mul_of_pos_left key rr, Nat.cast_nonneg (α:=ℚ) X,
    Nat.cast_nonneg (α:=ℚ) Y, show (0:ℚ) ≤ 2*A/(2*(t:ℚ)) by positivity]

namespace Params
variable (h : Params m t R d)
include h

theorem negative {j : ℕ} (hj : j < m) :
    groupCost (4*R) d (widths m t d) (caps m t) (3*j) < 0 ∧
    2*(caps m t (3*j+1)+caps m t (3*j+2))+caps m t (3*j)+caps m t (3*j+3) < 6*t := by
  have := h.band.bot
  have e := rise hj (by omega : 0 < t)
  have s := h.inside j
  rw [e] at s
  constructor
  · rw [exact_cost (a:=widths m t d) (u:=caps m t) (i:=3*j) (show 0 < 2*t by omega) h.band.total s
      (by simp [widths]) (by simp [widths]) (by simp [widths]) (by simp [widths])
      (by simp [caps]) (by simp only [caps,a1,e]) (by simp only [caps,a2,e]) (by simp [caps])]
    exact shortfall h.band.rank h.band.bot h.band.top _ _ _
  simp only [caps,a0,a1,a2,a3,e]
  omega

end Params

theorem obstruction (ht : 5 ≤ t) (top : t ≤ 9) (hm : 0 < m) (R₀ : ℕ) :
    ∃ r d a u, R₀ ≤ r ∧ Band r t d ∧ Word (2*r) d (3*(2*m)) a u ∧
      listOK (2*r) d (3*(2*m)) a ∧ (∀ i, u i ≤ 4*t-1) ∧
      tally d (cutoff t) (3*(2*m)) a u = 2*m ∧
      (∑ i ∈ range (3*(2*m)), a i) = r*t*(3*(2*m))+2*m*t ∧
      ∀ j < m, alarm d (cutoff t) a u (3*j)=1 ∧ groupCost r d a u (3*j) < 0 ∧
        2*(u (3*j+1)+u (3*j+2))+u (3*j)+u (3*j+3) < 6*t := by
  let R := R₀ + size m t + 5
  let d := t*(3*(4*R)-1)
  have h : Params m t R d := ⟨⟨by unfold R;omega,ht,top,rfl⟩,hm,by unfold R;omega⟩
  have w := h.word
  refine ⟨4*R,d,_,_,by unfold R;omega,h.band,w,(list_iff w.pos w.pa).mpr ?_,?_,
    h.saturated,h.total,fun j hj => ⟨h.alarm_on j,h.negative hj⟩⟩
  · rwa [← w.unique]
  intro i
  obtain ⟨j,p⟩ := cases3 i
  have := path hm (by omega : 0 < t) j
  rcases p with rfl|rfl|rfl <;> simp only [caps,a0,a1,a2] <;> omega

end E612.Odd.Discharge.Wave
