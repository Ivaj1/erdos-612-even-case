import Odd.Window

/-! The small remaining multipliers cannot be eliminated by the two
earlier sufficient arithmetic tests. This does not decide their truth. -/
namespace E612.Odd
variable {r t n a h m : ℕ}

theorem no_closing (hr : 13 ≤ r) (ht : t ≤ 9) : ¬closing r t := by
  intro he
  have s := he.2.2.1
  have h₁ := Nat.mul_le_mul_right (2*r-1) s
  have h₂ := Nat.div_mul_le_self (t*(3*r-1)) (2*r-1)
  have h₃ := Nat.mul_le_mul_right (3*r-1) ht
  have h₄ := Nat.mul_le_mul_right (2*r-1) (show 25 ≤ t+(2*r-1) by omega)
  omega

theorem no_triple (hr : 13 ≤ r) (ht : 4 ≤ t) (ht' : t ≤ 9) :
    ¬testTriple r t n a h m := by
  intro e
  obtain ⟨hn,ha,hh,hm,width,bulk,long,high,slope,end1,end2,gap⟩ := e
  have a9 : t=9 → 2 ≤ a := by
    rintro rfl
    by_contra! b
    rw [show a=1 by omega] at bulk
    unfold Uniform.z at bulk
    omega
  have h₀ : 3*t/2 ≤ h := by
    by_contra! b
    have bad := Nat.mul_le_mul_left (2*r-2) (show h+1 ≤ 3*t/2 by omega)
    interval_cases t <;> omega
  have a₀ : n ≤ a*n := Nat.le_mul_of_pos_left _ ha
  have a₁ : t=9 → 2*n ≤ a*n := fun e => Nat.mul_le_mul_right n (a9 e)
  have m₀ := Nat.mul_le_mul_left m h₀
  unfold Uniform.z at end2
  rw [Nat.mul_assoc 6] at end2
  rw [Nat.mul_comm n (8*a),Nat.mul_assoc 8,Nat.mul_succ,Nat.add_mul] at gap
  interval_cases t <;> omega

theorem no_test (hr : 13 ≤ r) (ht : 4 ≤ t) (ht' : t ≤ 9) : test r t = false := by
  have h₁ := no_closing hr ht'
  have h₂ := fun n a h m => no_triple (n:=n) (a:=a) (h:=h) (m:=m) hr ht ht'
  simp only [test,rounded,twoSlopes,extra,standard,fit,h₁,h₂,decide_false,Bool.or_false]

end E612.Odd
