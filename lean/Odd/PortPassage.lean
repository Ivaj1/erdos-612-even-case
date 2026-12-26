import Odd.PortSector

/-! At fixed rank the local inequalities telescope through passages of
arbitrary length. The steps in the two mixed paths need different ranks. -/
namespace E612.Odd.Port
open Scalar Finset
set_option maxHeartbeats 2600000
variable {r d t n i k : ℕ} {a u : ℕ → ℕ}

def middle (u : ℕ → ℕ) (i k : ℕ) := ∑ j ∈ range (k+1), u (i+3*j+1)

theorem telescope (hr : 193 ≤ r) (ht : t=8 ∨ t=9) (hd : d=t*(3*r-1))
    (h : Word (2*r) d n a u) (same : u i = u (i+1))
    (g : ∀ j ≤ k, Sector t (a (i+3*j)) (a (i+3*j+1))
      (u (i+3*j)) (u (i+3*j+1)) (u (i+3*j+2))) :
    186*(t*(k+1))+63*a i+12*a (i+3*k+2) ≤
      186*middle u i k+63*a (i+3*k+3)+12*a (i+2) := by
  induction k with
  | zero =>
    have v := deposit hr ht hd h i (g 0 le_rfl)
    have l := h.drift i
    simp [middle]
    omega
  | succ k ih =>
    have prev := ih (fun j hj => g j (by omega))
    have v := deposit hr ht hd h _ (g (k+1) le_rfl)
    let j := i+3*(k+1)
    have c := h.drift j
    have e : a (j+2)+u j=a (i+3*k+2)+u (j+1) := by
      have hh := h.drift (i+3*k+2)
      rwa [show i+3*k+2+3=j+2 by unfold j;omega,show i+3*k+2+1=j by unfold j;omega,
        show i+3*k+2+2=j+1 by unfold j;omega] at hh
    have eq : middle u i (k+1)=middle u i k+u (j+1) := by
      unfold middle;rw [sum_range_succ]
    rw [show i+3*k+3=j by unfold j;omega] at prev
    rw [eq,Nat.mul_succ t (k+1)]
    unfold j at *
    omega

theorem finish {x y z v p q : ℕ} (hr : 193 ≤ r) (ht : t=8 ∨ t=9) (hd : d=t*(3*r-1))
    (start : x+x+v = d+p) (hp : p ≤ t+5) (hv : 0 < v)
    (last : y+z+z = d+1) (hy : 0 < y)
    (cap : q ≤ 2*t-3) (pair : y+z*q ≤ 2*r*q) :
    123*x+12*v+51*z ≤ 186*(r*t) := by
  have sm : z ≤ 2*r := by
    by_contra! no
    have := Nat.mul_le_mul_right q no.le
    omega
  have aux := Nat.mul_le_mul sm (show 2*t-3-q ≤ 2*t-3-q from le_rfl)
  rw [Nat.mul_sub z (2*t-3) q,Nat.mul_sub (2*r) (2*t-3) q] at aux
  have low := Nat.mul_le_mul_left z cap
  have up := Nat.mul_le_mul_left (2*r) cap
  have bound : y+z*(2*t-3) ≤ 2*r*(2*t-3) := by omega
  rcases ht with rfl|rfl <;> norm_num at bound hd ⊢ <;> omega

/-- The interior of a passage includes its first centre and its last
right neighbour. The two exterior copies of the equal widths are omitted. -/
theorem passage (hr : 193 ≤ r) (ht : t=8 ∨ t=9) (hd : d=t*(3*r-1))
    (h : Word (2*r) d n a u)
    (first : a i=a (i+1)) (same : u i=u (i+1)) (low : u i ≤ t+5)
    (last : a (i+3*k+2)=a (i+3*k+3)) (thin : u (i+3*k+2)=1)
    (top : u (i+3*k+1) ≤ 2*t-3)
    (g : ∀ j ≤ k, Sector t (a (i+3*j)) (a (i+3*j+1))
      (u (i+3*j)) (u (i+3*j+1)) (u (i+3*j+2))) :
    r*t*(3*k+2) ≤ ∑ j ∈ range (3*k+2), a (i+(j+1)) := by
  have tel := telescope hr ht hd h same g
  have bound : 123*a i+12*a (i+2)+51*a (i+3*k+2) ≤ 186*(r*t) := by
    have b := h.eq (i+3*k+1)
    have v := h.pair (i+3*k+1)
    rw [show i+3*k+1+1=i+3*k+2 by omega,show i+3*k+1+2=i+3*k+3 by omega,← last,thin] at b
    rw [show i+3*k+1+1=i+3*k+2 by omega,thin,mul_one,mul_one] at v
    exact finish hr ht hd (by have e := h.eq i; rwa [← first,← same] at e) low (h.live _)
      b (h.live _) top v
  have mass (s : ℕ) :
      ∑ j ∈ range (3*s), a (i+j) = d*s+∑ j ∈ range s, u (i+3*j+1) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show 3*(s+1)=3*s+1+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,ih,
        sum_range_succ,Nat.mul_succ d,← Nat.add_assoc i,← Nat.add_assoc i]
      have := h.eq (i+3*s)
      omega
  have eq := mass (k+1)
  rw [show 3*(k+1)=3*k+2+1 by omega,sum_range_succ'] at eq
  have bal : d*(k+1)+t*(k+1)=r*t*(3*k+2)+r*t := by
    have b : d+t=3*r*t := by
      rw [hd,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤3*r)]
      ring
    rw [← Nat.add_mul,b];ring
  rw [←last] at tel
  unfold middle at tel
  simp only [Nat.add_zero] at eq
  omega
end E612.Odd.Port
