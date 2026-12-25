import Odd.PhaseCharge

/-! An exact word with an arbitrarily long string of consecutive
underfunded groups. The return path is essential. -/
namespace E612.Odd.Discharge.Wave
open Scalar Palette

def tri (f g h : ℕ → ℕ) (i : ℕ) :=
  if i%3=0 then f (i/3) else if i%3=1 then g (i/3) else h (i/3)
variable {m t R d : ℕ}

@[simp] theorem a0 (f g h : ℕ → ℕ) (i : ℕ) : tri f g h (3*i)=f i := by
  simp [tri]
@[simp] theorem a1 (f g h : ℕ → ℕ) (i : ℕ) : tri f g h (3*i+1)=g i := by
  simp [tri,show (3*i+1)/3=i by omega,Nat.add_mod]
@[simp] theorem a2 (f g h : ℕ → ℕ) (i : ℕ) : tri f g h (3*i+2)=h i := by
  simp [tri,show (3*i+2)/3=i by omega,Nat.add_mod]
@[simp] theorem a3 (f g h : ℕ → ℕ) (i : ℕ) : tri f g h (3*i+3)=f (i+1) := by
  rw [← Nat.mul_succ,a0]
@[simp] theorem a4 (f g h : ℕ → ℕ) (i : ℕ) : tri f g h (3*i+4)=g (i+1) := by
  rw [show 3*i+4=3*(i+1)+1 by omega,a1]

theorem cases3 (i : ℕ) : ∃ j, i=3*j ∨ i=3*j+1 ∨ i=3*j+2 :=
  ⟨i/3,by omega⟩

theorem per {f g h : ℕ → ℕ} (a : Function.Periodic f m)
    (b : Function.Periodic g m) (c : Function.Periodic h m) :
    Function.Periodic (tri f g h) (3*m) := by
  intro i
  have l : (i+3*m)%3=i%3 := by omega
  have w : (i+3*m)/3=i/3+m := by omega
  simp only [tri,l,w,a _,b _,c _]

def height (m j : ℕ) := min (j%(2*m)) (2*m-j%(2*m))
def z (m t j : ℕ) := (2*t-1)*height m j
def size (m t : ℕ) := (2*t-1)*m
def tower (m t d : ℕ) := d+2*t-2-size m t
def x (m t j : ℕ) := 1+z m t j
def y (m t j : ℕ) := 1+(size m t-z m t (j+1))
def v (m t j : ℕ) := 2*t+z m t j-z m t (j+1)
def widths (m t d : ℕ) := tri (fun _ => tower m t d) (x m t) (y m t)
def caps (m t : ℕ) := tri (fun _ => 2*t) (v m t) (v m t)

theorem zp (m t : ℕ) : Function.Periodic (z m t) (2*m) := by
  intro j
  simp only [z,height,Nat.add_mod_right]

theorem wa (m t d : ℕ) : Function.Periodic (widths m t d) (3*(2*m)) :=
  per (fun _ => rfl) (fun j => by unfold x;rw [zp m t j])
    (fun j => by unfold y;rw [show j+2*m+1=j+1+2*m by omega,zp m t (j+1)])

theorem vu (m t : ℕ) : Function.Periodic (v m t) (2*m) := by
  intro j
  unfold v
  rw [show j+2*m+1=j+1+2*m by omega,zp m t (j+1),zp m t j]

theorem wu (m t : ℕ) : Function.Periodic (caps m t) (3*(2*m)) :=
  per (fun _ => rfl) (vu m t) (vu m t)

theorem bound (m t j : ℕ) : z m t j ≤ size m t :=
  Nat.mul_le_mul_left _ (show height m j ≤ m by unfold height;omega)

theorem rise (hj : j < m) (ht : 0 < t) : v m t j = 1 := by
  have l : height m j=j := by unfold height;rw [Nat.mod_eq_of_lt (by omega)];omega
  have u : height m (j+1)=j+1 := by unfold height;rw [Nat.mod_eq_of_lt (by omega)];omega
  unfold v z
  rw [l,u,Nat.mul_succ]
  omega

theorem path (hm : 0 < m) (ht : 0 < t) (j : ℕ) :
    v m t j = 1 ∨ v m t j = 4*t-1 := by
  rw [← periodic_mod (vu m t) j]
  generalize e : j%(2*m) = k
  have hk : k < 2*m := e ▸ Nat.mod_lt _ (by omega)
  by_cases l : k < m
  · exact .inl (rise l ht)
  have f : height m k=height m (k+1)+1 := by
    unfold height
    rw [Nat.mod_eq_of_lt hk]
    rcases eq_or_lt_of_le (show k+1 ≤ 2*m by omega) with p|p
    · rw [p,Nat.mod_self]; omega
    rw [Nat.mod_eq_of_lt p];omega
  right
  unfold v z
  rw [f,Nat.mul_succ]
  omega

structure Params (m t R d : ℕ) : Prop where
  band : Band (4*R) t d
  len : 0 < m
  wide : size m t+1 ≤ R

namespace Params
variable (h : Params m t R d)
include h

theorem tall : 2*R < tower m t d ∧ tower m t d ≤ 6*R*(2*t) ∧ 4*R < d := by
  have z := h.band.total
  have := h.band.rank
  have := h.band.top
  have := h.wide
  have a := Nat.mul_le_mul_left R h.band.bot
  have : 2*t-1 ≤ size m t := Nat.le_mul_of_pos_right _ h.len
  unfold tower
  rw [show 3*(4*R)*t=12*(R*t) by ring] at z
  rw [show 6*R*(2*t)=12*(R*t) by ring,mul_comm R 5] at *
  omega

theorem xy (j : ℕ) : 0 < x m t j ∧ x m t j ≤ R ∧ 0 < y m t j ∧ y m t j ≤ R := by
  have := bound m t j
  have := h.wide
  unfold x y
  omega

theorem pos (j : ℕ) : 0 < v m t j := by
  have := h.band.bot
  have := path h.len (by omega : 0 < t) j
  omega

theorem inside (j : ℕ) : tower m t d+x m t j+y m t j=d+v m t j := by
  have := h.wide
  have := h.tall.2.2
  have := bound m t (j+1)
  have p := h.pos j
  unfold tower x y v at *
  omega

theorem outside (j : ℕ) : y m t j+tower m t d+x m t (j+1)=d+2*t := by
  have := h.wide
  have := h.tall.2.2
  have := bound m t (j+1)
  unfold tower x y
  omega

end Params
end E612.Odd.Discharge.Wave
