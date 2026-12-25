import Odd.Excursion
import Odd.Contacts

/-! Separate the periods divisible by three from those with a single
orbit under steps of length three. -/
namespace E612.Odd.Scalar
open Finset
variable {r t d n : ℕ} {a u : ℕ → ℕ}

def longEnough (r t n : ℕ) :=
  if n%3 = 0 then r*t+19 ≤ 3*t+8*((n/3)*(t-1))
  else r*t+9 ≤ t+2*(n*(t-1))
instance (r t n : ℕ) : Decidable (longEnough r t n) := by unfold longEnough;infer_instance

theorem orbit_all (per : Function.Periodic a n) (neq : n%3 ≠ 0) (pos : 0 < n) (i : ℕ) :
    ∑ j ∈ range n, a (i+3*j) = ∑ j ∈ range n, a j := by
  rw [← rotate_total a per i]
  let f (j : ℕ) := 3*j%n
  refine sum_bij (fun j _ => f j) (fun j _ => mem_range.mpr (Nat.mod_lt _ pos)) ?_ ?_ ?_
  · intro x hx y hy same
    have x0 := mem_range.mp hx
    have y0 := mem_range.mp hy
    unfold f at same
    have cp : Nat.Coprime n 3 := by
      rw [Nat.coprime_comm]
      exact (Nat.prime_three.coprime_iff_not_dvd).mpr fun h => neq (Nat.mod_eq_zero_of_dvd h)
    have e : x%n=y%n := Nat.ModEq.cancel_left_of_coprime cp (show 3*x ≡ 3*y [MOD n] from same)
    rwa [Nat.mod_eq_of_lt x0,Nat.mod_eq_of_lt y0] at e
  · intro j hj
    have lt := mem_range.mp hj
    obtain ⟨w,eq⟩ : ∃ w : ℕ, 3*w%n=j := by
      rcases (show n%3=1 ∨ n%3=2 by omega) with h|h
      · refine ⟨(2*(n/3)+1)*j,?_⟩
        rw [← mul_assoc,show 3*(2*(n/3)+1)=1+2*n by omega,add_mul,one_mul,
          mul_right_comm 2 n j,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
      · refine ⟨(n/3+1)*j,?_⟩
        rw [← mul_assoc,show 3*(n/3+1)=1+n by omega,add_mul,one_mul,
          Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    exact ⟨w%n,mem_range.mpr (Nat.mod_lt _ pos),by unfold f;rw [Nat.mul_mod_mod,eq]⟩
  · intro j _
    unfold f
    rw [← periodic_mod per (i+3*j%n),Nat.add_mod_mod,periodic_mod per]

theorem Word.short_other (h : Word (2*r) d n a u) (hr : 2 ≤ r) (ht : 0 < t)
    (hd : d=t*(3*r-1)) (bad : failed r t n a) (neq : n%3 ≠ 0) :
    r*t+9 ≤ t+2*(n*(t-1)) := by
  have pos := h.pos
  obtain ⟨B,eq,small⟩ := h.triple.budget hr hd (bad.triple h.pa)
  obtain ⟨i,_,light,_⟩ := h.light hr hd bad
  have e := h.eq i
  have := h.full (i+1)
  have relation : d+t=3*(r*t) := by
    rw [hd,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ 3*r)]
    ring
  have lo : n * (a (i+2) - B) ≤ ∑ j ∈ range n, a j := by
    rw [← orbit_all h.pa neq pos (i+2)]
    simpa only [sum_const,card_range,smul_eq_mul] using
      (sum_le_sum (s:=range n) (fun j hj => h.triple.reach eq (i+2) j (mem_range.mp hj)))
  have cap : a (i+2)-B < r*t :=
    Nat.lt_of_mul_lt_mul_left ((lo.trans_lt bad).trans_eq (mul_comm _ _))
  rw [Nat.mul_sub,mul_one]
  omega

theorem Word.length (h : Word (2*r) d n a u) (hr : 2 ≤ r) (ht : 0 < t)
    (hd : d=t*(3*r-1)) (bad : failed r t n a) : longEnough r t n := by
  unfold longEnough
  split
  next yes =>
    let s := n/3
    have e : n=3*s := by unfold s; omega
    have q := (show Word (2*r) d (3*s) a u by rwa [← e])
    exact q.excursion hr ht hd (by rwa [← e])
  next no => exact h.short_other hr ht hd bad no

end E612.Odd.Scalar
