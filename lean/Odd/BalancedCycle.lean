import Odd.ScalarWord
/-! Exact quadratic balance around a cycle. The edge term has a fixed
sign on every pair whose combined mass is at least half the degree. -/
namespace E612.Odd.Scalar
open Finset Palette
variable {r t k n d : ℕ} {a u : ℕ → ℕ}

theorem pair_aux {x y p q : ℕ} (le : p ≤ q)
    (h : ∃ m ≤ k, x ≤ m*p ∧ x+y ≤ m*p+(k-m)*q) :
    x*q+y*p ≤ k*p*q := by
  obtain ⟨m,hm,l,b⟩ := h
  have e := Nat.mul_le_mul_right p b
  have f := Nat.mul_le_mul_right (q-p) l
  zify [le,hm] at e f ⊢
  linarith only [e,f]

theorem Word.pair (h : Word k d n a u) (i : ℕ) :
    a i*u (i+1) + a (i+1)*u i ≤ k*u i*u (i+1) := by
  rcases le_total (u i) (u (i+1)) with low|low
  · obtain ⟨m,z,b,_,e,_⟩ := h.previous i
    exact pair_aux low ⟨m,z,b,e⟩
  obtain ⟨m,z,b,e,_⟩ := h.rule i
  rw [add_comm,mul_right_comm k]
  exact pair_aux low ⟨m,z,b,e⟩

noncomputable def gap (r : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℚ := (r:ℚ) - (a i:ℚ)/u i
def weight (d : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℚ := 2*((a i:ℚ)+a (i+1))-d

theorem Word.joint (h : Word (2*r) d n a u) (i : ℕ) :
    0 ≤ gap r a u i + gap r a u (i+1) := by
  have e : (a i:ℚ)*u (i+1)+(a (i+1):ℚ)*u i ≤ 2*r*(u i:ℚ)*u (i+1) := by
    exact_mod_cast h.pair i
  have p : (0:ℚ) < u i := by exact_mod_cast h.full i
  have q : (0:ℚ) < u (i+1) := by exact_mod_cast h.full (i+1)
  unfold gap
  field_simp
  linarith

theorem Word.total (h : Word k d n a u) :
    3*(∑ i ∈ range n, a i) = d*n+∑ i ∈ range n, u i := by
  have hs : Function.Periodic (fun i => a (i+1)) n := by
    intro i
    dsimp only
    rw [show i+n+1=i+1+n by omega,h.pa (i+1)]
  have q := sum_congr (s₁:=range n) rfl (fun i _ => h.eq i)
  have sh : ∑ i ∈ range n, a (i+2) = ∑ i ∈ range n, a (i+1) := Circuit.shift hs
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sh,Circuit.shift h.pa,
    Circuit.shift h.pu,sum_const,card_range,smul_eq_mul,mul_comm n] at q
  omega

theorem Word.balance (h : Word k d n a u) (i : ℕ) :
    weight d a i + weight d a (i+1) = 2*((a (i+1):ℚ)+u (i+1)) := by
  have e : (a i:ℚ)+a (i+1)+a (i+2) = d+(u (i+1):ℚ) := by exact_mod_cast h.eq i
  unfold weight
  rw [show i+1+1=i+2 by omega]
  linarith

theorem quadratic (r : ℕ) {x v : ℕ} (hp : 0 < v) :
    let z := (r:ℚ) - (x:ℚ)/v
    2*((r:ℚ)+1)*(r*(v:ℚ)-x) = 2*v*z^2 + 2*((x:ℚ)+v)*z := by
  dsimp
  have vpos : (0:ℚ) < v := by exact_mod_cast hp
  field_simp
  ring

theorem Word.quad (h : Word k d n a u) (r : ℕ) (i : ℕ) :
    2*((r:ℚ)+1)*(r*(u (i+1):ℚ)-a (i+1)) =
    2*(u (i+1):ℚ)*(gap r a u (i+1))^2 +
    weight d a i * gap r a u (i+1) + weight d a (i+1) * gap r a u (i+1) := by
  rw [add_assoc,← add_mul,h.balance]
  exact quadratic r (h.full (i+1))

theorem Word.identity (h : Word (2*r) d n a u) (hr : 2 ≤ r) (hd : d=t*(3*r-1)) :
    2*((r:ℚ)+1)*(3*r-1)*((∑ i ∈ range n, (a i:ℚ))-r*t*n) =
    (∑ i ∈ range n, 2*(u i:ℚ)*(gap r a u i)^2) +
      ∑ i ∈ range n, weight d a i * (gap r a u i+gap r a u (i+1)) := by
  have hd' : (d:ℚ) = t*(3*(r:ℚ)-1) := by rw [hd];push_cast [Nat.cast_sub (by omega : 1 ≤ 3*r)];rfl
  have tot : 3*(∑ i ∈ range n, (a i:ℚ)) = (d:ℚ)*n + ∑ i ∈ range n, (u i:ℚ) := by
    exact_mod_cast h.total
  rw [hd'] at tot
  have pa : Function.Periodic (fun i => (a i:ℚ)) n := fun i => by dsimp only; rw [h.pa i]
  have pu : Function.Periodic (fun i => (u i:ℚ)) n := fun i => by dsimp only; rw [h.pu i]
  have ps : Function.Periodic (fun i => 2*(u i:ℚ)*(gap r a u i)^2) n := by
    intro i
    dsimp only [gap]
    rw [h.pu i,h.pa i]
  have pw : Function.Periodic (fun i => weight d a i * gap r a u i) n := by
    intro i
    dsimp only [weight,gap]
    rw [h.pa i,h.pu i,show i+n+1=i+1+n by omega,h.pa (i+1)]
  have eq := sum_congr (s₁:=range n) rfl (fun i _ => h.quad r i)
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,
    Circuit.shift pa,Circuit.shift pu,Circuit.shift ps,Circuit.shift pw] at eq
  simp only [mul_add (weight d a _),sum_add_distrib]
  have e : (∑ i ∈ range n, (u i:ℚ)) =
      3*(∑ i ∈ range n, (a i:ℚ)) - t*(3*(r:ℚ)-1)*n := by linarith
  rw [e] at eq
  linarith only [eq]

end E612.Odd.Scalar
