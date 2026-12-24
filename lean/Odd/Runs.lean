import Odd.Stroke

/-! One stroke has parameters u,v,w.  The left layer changes by w-v
and the right one by v-u at each repetition. The middle layer is chosen
to make the three degree inequalities exact. -/
namespace E612.Odd.Stroke

def tile (a : ℤ) (u : ℕ) : Tile := ⟨a.toNat,u⟩
def Room (k : ℕ) (a : ℤ) (u : ℕ) (b : ℤ) (v : ℕ) : Prop :=
  a*v + b*u + (u:ℤ)*v ≤ (k:ℤ)*u*v

def Fit (k d u v w : ℕ) (a c : ℤ) : Prop :=
  let b := (d:ℤ) + u - a - c
  let f := c + v - u
  (u:ℤ) ≤ a ∧ (v:ℤ) ≤ b ∧ (w:ℤ) ≤ f ∧ 0 ≤ c ∧
    Room k a u b v ∧ Room k b v f w ∧ Room k c w a u

variable {k d u v w p i n : ℕ} {a c : ℤ}

theorem Room.pair (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : Room k a u c v) : (tile a u).groups + (tile c v).groups ≤ k := by
  apply ceil_pair hu hv
  unfold Room at h
  have ha' : (↑a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
  have hc' : (↑c.toNat : ℤ) = c := Int.toNat_of_nonneg hc
  change a.toNat*v + c.toNat*u + u*v ≤ k*u*v
  zify
  rwa [ha',hc']

theorem triple (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hp : 0 < p)
    (h : Fit k d u v w a c) (g : Room k c p a u)
    (hl : 0 ≤ a + w - v) :
    Line k d (tile c p) a.toNat (tile (c+v-u) w) (a+w-v).toNat 3 (d+v) := by
  obtain ⟨ha,hb,hc,hn,h₁,h₂,_⟩ := h
  let b := (d:ℤ)+u-a-c
  let f := c+v-u
  have g₁ := Room.pair hp hu hn (by omega) g
  have g₂ := Room.pair hu hv (by omega) (by omega) h₁
  have g₃ := Room.pair hv hw (by omega) (by omega) h₂
  have l₁ : At k d (tile c p) (tile a u) b.toNat :=
    ⟨hu,by simp [tile]; omega,g₁,by simp only [tile,b]; omega⟩
  have l₂ : At k d (tile a u) (tile b v) f.toNat :=
    ⟨hv,by simp [tile,b]; omega,g₂,by simp only [tile,b,f]; omega⟩
  have l₃ : At k d (tile b v) (tile f w) (a+w-v).toNat :=
    ⟨hw,by simp [tile,f]; omega,g₃,by simp only [tile,b,f]; omega⟩
  have e : d+v = a.toNat+(b.toNat+(f.toNat+0)) := by unfold b f; omega
  rw [e]
  exact .cons l₁ (.cons l₂ (.cons l₃ (.nil _ _)))

def move (a : ℤ) (u v i : ℕ) : ℤ := a + i*((u:ℤ)-v)
@[simp] theorem start (a : ℤ) (u v : ℕ) : move a u v 0 = a := by simp [move]
theorem next (a : ℤ) (u v i : ℕ) : move a u v (i+1) = move a u v i + u - v := by
  unfold move; push_cast; ring

set_option maxHeartbeats 2000000 in
theorem segment (h₀ : Fit k d u v w a c)
    (h₁ : Fit k d u v w (move a w v n) (move c v u n))
    (hi : i ≤ n) : Fit k d u v w (move a w v i) (move c v u i) := by
  by_cases hz : n = 0
  · simp only [show i = 0 by omega,start]; exact h₀
  have hn : 0 < (n:ℤ) := by omega
  have e : 0 ≤ (n:ℤ) - i := by omega
  have e' : 0 ≤ (i:ℤ) := by omega
  simp only [Fit,Room,move] at h₀ h₁ ⊢
  obtain ⟨a₀,b₀,c₀,d₀,x₀,y₀,z₀⟩ := h₀
  obtain ⟨a₁,b₁,c₁,d₁,x₁,y₁,z₁⟩ := h₁
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply le_of_mul_le_mul_left _ hn
  all_goals linarith only [mul_le_mul_of_nonneg_left a₀ e,mul_le_mul_of_nonneg_left a₁ e',
    mul_le_mul_of_nonneg_left b₀ e,mul_le_mul_of_nonneg_left b₁ e',
    mul_le_mul_of_nonneg_left c₀ e,mul_le_mul_of_nonneg_left c₁ e',
    mul_le_mul_of_nonneg_left d₀ e,mul_le_mul_of_nonneg_left d₁ e',
    mul_le_mul_of_nonneg_left x₀ e,mul_le_mul_of_nonneg_left x₁ e',
    mul_le_mul_of_nonneg_left y₀ e,mul_le_mul_of_nonneg_left y₁ e',
    mul_le_mul_of_nonneg_left z₀ e,mul_le_mul_of_nonneg_left z₁ e']

theorem run (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hp : 0 < p)
    (hn : 0 < n) (h₀ : Fit k d u v w a c)
    (h₁ : Fit k d u v w (move a w v n) (move c v u n)) (g : Room k c p a u) :
    Line k d (tile c p) a.toNat (tile (move c v u n) w) (move a w v n).toNat
      (3*n) (n*(d+v)) := by
  have each := fun i (hi : i ≤ n) => segment h₀ h₁ hi
  suffices ∀ i, i ≤ n → 0 < i →
      Line k d (tile c p) a.toNat (tile (move c v u i) w) (move a w v i).toNat
        (3*i) (i*(d+v)) from this n le_rfl hn
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    intro hi _
    have last : 0 ≤ move a w v (i+1) := le_trans (by omega) (each (i+1) hi).1
    rw [next] at last
    have atI := each i (by omega)
    rw [next,next,Nat.mul_succ 3 i,Nat.succ_mul i (d+v)]
    cases i with
    | zero =>
      simp only [start,Nat.mul_zero,Nat.zero_add,Nat.zero_mul] at last ⊢
      exact triple hu hv hw hp h₀ g last
    | succ i =>
      exact (ih (by omega) (by omega)).join (triple hu hv hw hw atI atI.2.2.2.2.2.2 last)

end E612.Odd.Stroke
