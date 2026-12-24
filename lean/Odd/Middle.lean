import Odd.Remaining
import Odd.Optimized

/-! A uniform range from the earlier two-slope construction, and an
arithmetic audit of the filters at the three exceptional multipliers. -/
namespace E612.Odd
variable {r t n a h m : ℕ}

theorem long_negative (hr : 384 ≤ r) (ht : 214 ≤ t) : ¬Claim r (t*(3*r-1)) := by
  apply Uniform.tail9 (by omega) (by omega)
  have hp := Nat.mul_le_mul_left (r/9-42) ht
  have he := congrArg (fun x => x*t) (Nat.sub_add_cancel (show 42 ≤ r/9 by omega))
  rw [Nat.mul_comm _ 214] at hp
  rw [Nat.add_mul] at he
  rw [Nat.mul_assoc]
  omega

theorem no_extra_triple (hr : 13 ≤ r) (ht : t = 10 ∨ t = 11 ∨ t = 13) :
    ¬testTriple r t n a h m := by
  intro e
  obtain ⟨hn,ha,hh,hm,width,bulk,long,high,slope,end1,end2,gap⟩ := e
  have ha' : (3*t+15)/16 ≤ a := by
    by_contra! bad
    have a' := Nat.mul_le_mul_left (2*r-3*n) (show 8*a ≤ 8*((3*t+15)/16-1) by omega)
    have a'' := Nat.mul_le_mul_right n (show 6*a ≤ 6*((3*t+15)/16-1) by omega)
    unfold Uniform.z at bulk
    rcases ht with rfl|rfl|rfl <;> omega
  have h₀ : 3*t/2 ≤ h := by
    by_contra! bad
    have bad' := Nat.mul_le_mul_left (2*r-2) (show h+1 ≤ 3*t/2 by omega)
    rcases ht with rfl|rfl|rfl <;> omega
  have a₀ := Nat.mul_le_mul_right n ha'
  have m₀ := Nat.mul_le_mul_left m h₀
  unfold Uniform.z at end2
  rw [Nat.mul_assoc] at end2
  rw [Nat.mul_comm n (8*a),Nat.mul_assoc 8,Nat.mul_succ,Nat.add_mul] at gap
  rcases ht with rfl|rfl|rfl <;> omega

theorem no_extra_test (hr : 13 ≤ r) (ht : t = 10 ∨ t = 11 ∨ t = 13) : test r t = false := by
  have h₁ : ¬closing r t := by
    intro he
    have s := he.2.2.1
    have h₁ := Nat.mul_le_mul_right (2*r-1) s
    have h₂ := Nat.div_mul_le_self (t*(3*r-1)) (2*r-1)
    have h₃ := Nat.mul_le_mul_left (t+2*r-1) (show 25 ≤ 2*r-1 by omega)
    have h₄ := Nat.mul_le_mul_right (2*r-1) (show 35 ≤ t+(2*r-1) by omega)
    rcases ht with rfl|rfl|rfl <;> omega
  have h₂ := fun n a h m => no_extra_triple (n:=n) (a:=a) (h:=h) (m:=m) hr ht
  simp only [test,rounded,twoSlopes,extra,standard,fit,h₁,h₂,decide_false,Bool.or_false]

end E612.Odd
