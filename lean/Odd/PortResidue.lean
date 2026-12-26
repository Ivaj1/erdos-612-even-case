import Odd.PortWalk
namespace E612.Odd.Port
variable {r : ℕ}
set_option maxHeartbeats 2600000

/-- The active set of even one centred transition may have many holes. -/
theorem holes8 (hr : 193 ≤ r) :
    Occurs r (8*(3*r-1)) (r*8) (r*8) (r*8+4) 6 12 8 ↔ 3 ∣ r := by
  rw [← frame_iff (by omega)]
  constructor
  · intro hit
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,_,_⟩ := hit
    unfold Scalar.contact at c
    dsimp only at c
    omega
  rintro ⟨j,rfl⟩
  let d := 8*(3*(3*j)-1)
  let l := d+6-(3*j*8+3*j*8)
  let h := d+8-(3*j*8+(3*j*8+4))
  have L := Nat.mul_le_mul_right (d+l+3*j*8)
    (show 1 ≤ 2*(3*j)-((3*j*8-1)/6+1) by omega)
  have R := Nat.mul_le_mul_right (d+h+(3*j*8+4))
    (show 1 ≤ 2*(3*j)-((3*j*8+4-1)/8+1) by omega)
  simp only [one_mul,l,h,d] at L R
  simp only [Frame,Scalar.contact]
  omega

theorem holes9 (hr : 193 ≤ r) :
    Occurs r (9*(3*r-1)) (r*9) (r*9) (r*9+9) 6 18 9 ↔ 2 ∣ r := by
  rw [← frame_iff (by omega)]
  constructor
  · intro hit
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,_,_⟩ := hit
    unfold Scalar.contact at c
    dsimp only at c
    omega
  rintro ⟨j,rfl⟩
  let d := 9*(3*(2*j)-1)
  let l := d+6-(2*j*9+2*j*9)
  let h := d+9-(2*j*9+(2*j*9+9))
  have L := Nat.mul_le_mul_right (d+l+2*j*9)
    (show 1 ≤ 2*(2*j)-((2*j*9-1)/6+1) by omega)
  have R := Nat.mul_le_mul_right (d+h+(2*j*9+9))
    (show 1 ≤ 2*(2*j)-((2*j*9+9-1)/9+1) by omega)
  simp only [one_mul,l,h,d] at L R
  simp only [Frame,Scalar.contact]
  omega
end E612.Odd.Port
