import Odd.DilateDrift

/-! Three turns, with an arbitrary amount of space between turns.
The excess w i is attached to the middle of the triple starting at i. -/
namespace E612.Odd.Window
open Finset
variable {k s t i n r : ℕ}

def q (k : ℕ) := 6*k+2

def off (k j p : ℕ) : ℤ :=
  let a : ℤ := if j = 0 then 0 else -1
  let b : ℤ := if j = 1 then 1 else 0
  let e : ℤ := if 3*k < p then 1 else 0
  if p%3 = 0 then a+e else if p%3 = 1 then b else -a-b-e

def level (k i : ℕ) := off k (i/q k%3) (i%q k)
def impulse (k i : ℕ) : ℤ := if i%q k = 3*k then 1 else 0
def low (k i : ℕ) := i%q k%3=0
instance (k i : ℕ) : Decidable (low k i) := by unfold low; infer_instance
def pulse (k s t i : ℕ) := (↑(s*t:ℕ)+level k i : ℤ).toNat
def cap (k t i : ℕ) := if low k i then t-1 else 2*t

theorem qp (k : ℕ) : 0 < q k := by unfold q;omega

theorem shift_period (k i : ℕ) :
    (i+3*q k)%q k=i%q k ∧ (i+3*q k)/q k%3=i/q k%3 := by
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (qp k), Nat.add_mod_right]
  exact ⟨rfl,rfl⟩

theorem pulse_period (k s t : ℕ) : Function.Periodic (pulse k s t) (3*q k) := by
  intro i
  unfold pulse level
  rw [(shift_period k i).1,(shift_period k i).2]

theorem cap_period (k t : ℕ) : Function.Periodic (cap k t) (3*q k) := by
  intro i
  have h : low k (i+3*q k) ↔ low k i := by unfold low; rw [(shift_period k i).1]
  simp only [cap,h]

theorem move (k i : ℕ) :
    ((i+1)%q k=i%q k+1 ∧ (i+1)/q k%3=i/q k%3) ∨
    (i%q k+1=q k ∧ (i+1)%q k=0 ∧ (i+1)/q k%3=(i/q k%3+1)%3) := by
  have e : i+1 = i%q k+1 + i/q k*q k := by
    have := Nat.mod_add_div i (q k)
    rw [Nat.mul_comm (q k)] at this
    omega
  have h : i%q k < q k := Nat.mod_lt _ (qp k)
  rw [e,Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (qp k)]
  rcases (Nat.succ_le_of_lt h).eq_or_lt with a|a
  · right
    rw [show i%q k+1=q k from a,Nat.mod_self,Nat.div_self (qp k),Nat.mod_add_mod]
    exact ⟨rfl,rfl,by rw [Nat.add_comm 1]⟩
  · left
    rw [Nat.mod_eq_of_lt a,Nat.div_eq_of_lt a,zero_add]
    exact ⟨rfl,rfl⟩

theorem separated (k i : ℕ) : ¬(low k i ∧ low k (i+1)) := by
  unfold low
  have h := move k i
  unfold q at *
  omega

theorem limited (k i : ℕ) : -1 ≤ level k i ∧ level k i ≤ 1 := by
  unfold level off
  dsimp
  split_ifs <;> omega

set_option maxHeartbeats 1200000
private theorem core (k j p : ℕ) :
    off k j p+off k j (p+1)+off k j (p+1+1) =
    -(if p=3*k then (1:ℤ) else 0) := by
  unfold off
  dsimp
  rcases (show p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 by omega) with a|a|a
  · rw [ite_eq_left a,ite_eq_right (by omega : ¬(p+1)%3=0),
      ite_eq_left (by omega : (p+1)%3=1),ite_eq_right (by omega : ¬(p+1+1)%3=0),
      ite_eq_right (by omega : ¬(p+1+1)%3=1)]
    split_ifs <;> omega
  · rw [ite_eq_right (by omega : ¬p%3=0),ite_eq_left a,ite_eq_right (by omega : ¬(p+1)%3=0),
      ite_eq_right (by omega : ¬(p+1)%3=1),ite_eq_left (by omega : (p+1+1)%3=0)]
    split_ifs <;> omega
  · rw [ite_eq_right (by omega : ¬p%3=0),ite_eq_right (by omega : ¬p%3=1),
      ite_eq_left (by omega : (p+1)%3=0),ite_eq_right (by omega : ¬(p+1+1)%3=0),
      ite_eq_left (by omega : (p+1+1)%3=1)]
    split_ifs <;> omega

private theorem wrap (j : ℕ) (h : j < 3) :
    (if (j+1)%3=0 then (0:ℤ) else -1) =
      -(if j=0 then (0:ℤ) else -1) - (if j=1 then 1 else 0) - 1 ∧
    (if (j+1)%3=1 then (1:ℤ) else 0) =
      (if j=0 then (0:ℤ) else -1) + 1 := by
  interval_cases j <;> decide

theorem shape (k i : ℕ) (hk : 0 < k) :
    level k i + level k (i+1)+level k (i+2) = -impulse k i := by
  have hh : i%q k < q k := Nat.mod_lt _ (qp k)
  have h : i/q k%3 < 3 := Nat.mod_lt _ (by decide)
  have e := move k i
  have f := move k (i+1)
  unfold level impulse
  rcases e with ⟨a,b⟩|⟨g,a,b⟩ <;> rcases f with ⟨c,d⟩|⟨h',c,d⟩
  · rw [d,c,a,b];exact core _ _ _
  · rw [d,c,a,b]
    rw [a] at h'
    generalize i/q k%3 = j at *
    generalize i%q k = p at *
    unfold q at h'
    unfold off
    dsimp
    rw [ite_eq_left (by omega : p%3=0),ite_eq_right (by omega : ¬(p+1)%3=0),
      ite_eq_left (by omega : (p+1)%3=1), ite_eq_left (by omega : 3*k<p),
      ite_eq_right (by omega : ¬p=3*k), (wrap j h).1]
    split_ifs <;> omega
  · rw [d,c,a,b]
    generalize i/q k%3 = j at *
    generalize i%q k = p at *
    unfold q at g
    unfold off
    dsimp
    rw [ite_eq_right (by omega : ¬p%3=0),ite_eq_left (by omega : p%3=1),
      ite_eq_right (by omega : ¬p=3*k),(wrap j h).1,(wrap j h).2]
    split_ifs <;> omega
  · unfold q at *
    omega
theorem pulse_eq (k i : ℕ) (h : 2 ≤ s*t) :
    (pulse k s t i : ℤ) = s*(t:ℤ)+level k i := by
  unfold pulse
  rw [Int.toNat_of_nonneg (by have := limited k i; omega),Nat.cast_mul]

theorem triples (k i : ℕ) (hk : 0 < k) (h : 2 ≤ s*t) :
    Table.Drift.motion t s (pulse k s t) i = -impulse k i := by
  unfold Table.Drift.motion
  rw [pulse_eq k _ h,pulse_eq k _ h,pulse_eq k _ h]
  linarith only [shape k i hk]

end E612.Odd.Window
