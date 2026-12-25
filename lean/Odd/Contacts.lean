import Odd.ScalarWord
/-! A five-width test without any search for a clique size. -/
namespace E612.Odd.Scalar
open Palette
variable {k n d r t : ℕ} {a u : ℕ → ℕ}

def contact (k x y z p q w : ℕ) :=
  let m := (y-1)/q+1
  m ≤ k ∧ y + (x-(k-m)*p) + (z-(k-m)*w) ≤ m*q

instance (k x y z p q w : ℕ) : Decidable (contact k x y z p q w) := by
  unfold contact; infer_instance

theorem contact_pivot {x y z p q w : ℕ} (h : contact k x y z p q w) :
    Pivot k x y z p q w := by
  unfold contact at h
  dsimp only at h
  refine ⟨_,h.1,?_,?_,?_,?_⟩
  all_goals try rw [Nat.mul_add]
  all_goals omega

theorem Word.contacts (h : Word k d n a u) (i : ℕ) :
    contact k (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) := by
  let b := a (i+1)
  let q := u (i+1)
  let m := (b-1)/q
  have bp : 0 < b := h.live _
  have qp : 0 < q := h.full _
  have le : b ≤ k*q := (h.rule i).size
  have mk : m < k := (Nat.div_lt_iff_lt_mul qp).mpr (by omega)
  have lo : m*q < b := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  have hi : b ≤ (m+1)*q := by
    have := (Nat.div_lt_iff_lt_mul qp).mp (show (b-1)/q < m+1 by omega)
    omega
  rw [Nat.add_mul,one_mul] at hi
  have occ : 0 < part b q m := by unfold part; omega
  let j := k-(m+1)
  have slot : m+1+j=k := by unfold j;omega
  have both := share slot (h.previous i) (h.rule i) (h.rule (i+1)) occ
  obtain ⟨M,s₁,s₂,s₃,s₄,_⟩ := h.rule i
  obtain ⟨_,l₁,l₂,_,l₃,_⟩ := h.previous i
  obtain ⟨_,r₁,r₂,r₃,_,_⟩ := h.rule (i+1)
  have x := both_ways slot s₁ s₂ s₃ ⟨_,l₁,l₂,l₃⟩ occ
  have z := both_ways slot s₁ s₂ s₄ ⟨_,r₁,r₂,r₃⟩ occ
  have p := h.full i
  have w := h.full (i+2)
  change m+1 ≤ k ∧ b + (a i-j*u i) + (a (i+2)-j*u (i+2)) ≤ (m+1)*q
  change 0 < a (i+1) at bp
  change 0 < u (i+1) at qp
  change m*u (i+1) < a (i+1) at lo
  change a (i+1) ≤ m*u (i+1)+u (i+1) at hi
  rw [Nat.add_mul,one_mul]
  unfold part at both x z occ
  unfold b q at *
  omega

def listOK (k d n : ℕ) (a : ℕ → ℕ) :=
  let u := excess d n a
  ∀ i < n, 0 < a i ∧ 0 < u i ∧
    contact k (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2))

theorem periodic_mod {α : Type} {f : ℕ → α} (h : Function.Periodic f n) (i : ℕ) :
    f (i%n) = f i := by
  have e := h.nat_mul (i/n) (i%n)
  rw [Nat.cast_id,Nat.mul_comm,Nat.mod_add_div] at e
  exact e.symm

theorem list_iff (pos : 0 < n) (per : Function.Periodic a n) :
    listOK k d n a ↔ Word k d n a (excess d n a) := by
  constructor
  · intro go
    let v := excess d n a
    have pv : Function.Periodic v n := by
      intro i
      unfold v excess
      rw [show i+n+(n-1)=i+(n-1)+n by omega,show i+n+1=i+1+n by omega,per _,per _,per _]
    have all (i : ℕ) : 0 < a i ∧ 0 < v i ∧
        contact k (a i) (a (i+1)) (a (i+2)) (v i) (v (i+1)) (v (i+2)) := by
      have e := go (i%n) (Nat.mod_lt _ pos)
      have qa (j : ℕ) : a (i%n+j) = a (i+j) := by
        rw [← periodic_mod per (i%n+j),Nat.mod_add_mod,periodic_mod per]
      have qv (j : ℕ) : v (i%n+j) = v (i+j) := by
        rw [← periodic_mod pv (i%n+j),Nat.mod_add_mod,periodic_mod pv]
      change 0 < a (i%n) ∧ 0 < v (i%n) ∧ contact k _ _ _ (v (i%n)) (v (i%n+1)) (v (i%n+2)) at e
      rwa [periodic_mod per,periodic_mod pv,qa,qa,qv,qv] at e
    refine ⟨pos,per,pv,fun i => (all i).1,fun i => (all i).2.1,?_,
      fun i => contact_pivot (all i).2.2⟩
    intro i
    have e : 0 < excess d n a (i+1) := (all (i+1)).2.1
    unfold excess at e ⊢
    rw [show i+1+(n-1)=i+n by omega,per i] at e ⊢
    rw [show i+1+1=i+2 by omega] at e ⊢
    omega
  · intro h i _
    exact ⟨h.live i,h.full i,h.contacts i⟩

end E612.Odd.Scalar
