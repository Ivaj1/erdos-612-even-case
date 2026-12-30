import MarshWhole

namespace E612.ScopeAudit
open HalfCore

def contact (k x y z p q w : Nat) :=
  let m := (y-1)/q+1
  m ≤ k ∧ y + (x-(k-m)*p) + (z-(k-m)*w) ≤ m*q

theorem trunc (x v : Nat) : ((x-v:Nat):Int) = max 0 ((x:Int)-v) := by omega
def sumNat (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => sumNat a m + a m

theorem castSum (v : Nat → Nat) (n : Nat) :
    (sumNat v n : Int) = total (fun i => (v i : Int)) 0 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNat,Int.natCast_add,ih,join _ 0 k 1]
    simp [total]

theorem toContact {R x y z p q w : Nat} {k : Int} (py : 0 < y) (pq : 0 < q)
    (c : Contact R x y z p q w k) : contact (2*R) x y z p q w := by
  let l := (y-1)/q
  let m := l+1
  have lo : l*q < y := by have : l*q ≤ y-1 := Nat.div_mul_le_self _ _; omega
  have hi : y ≤ m*q := by
    have := Nat.lt_mul_div_succ (y-1) pq
    rw [Nat.mul_comm q] at this
    change y-1 < m*q at this
    omega
  obtain ⟨a,b,d,e⟩ := c
  have lo' := Int.ofNat_lt.mpr lo
  have hi' := Int.ofNat_le.mpr hi
  rw [Int.natCast_mul] at lo' hi'
  have eq : k = m := by
    by_cases h : k ≤ (l:Int)
    · have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ (q:Int) by omega)
      omega
    by_cases j : (m:Int) ≤ k-1
    · have := Int.mul_le_mul_of_nonneg_right j (show 0 ≤ (q:Int) by omega)
      omega
    omega
  subst k
  have hm : m ≤ 2*R := by omega
  refine ⟨hm,?_⟩
  apply Int.ofNat_le.mp
  change ((y+(x-(2*R-m)*p)+(z-(2*R-m)*w):Nat):Int) ≤ ((m*q:Nat):Int)
  rw [Int.natCast_add,Int.natCast_add,trunc,trunc,Int.natCast_mul,Int.natCast_mul,
      Int.natCast_mul,Int.ofNat_sub hm,Int.natCast_mul]
  exact e

def word (R t n : Nat) (v u : Nat → Nat) :=
  let d := t*(3*R-1)
  0<n ∧ (∀ i, v (i+n) = v i) ∧ (∀ i, u (i+n) = u i) ∧
  (∀ i, 1 ≤ v i ∧ v i ≤ 2*d) ∧ (∀ i, 1 ≤ u i) ∧
  (∀ i, v i + v (i+1) + v (i+2) = d + u (i+1)) ∧
  (∀ i, contact (2*R) (v i) (v (i+1)) (v (i+2)) (u i) (u (i+1)) (u (i+2))) ∧
  sumNat v n < R*t*n

theorem eleven (R : Nat) (hr : 360 ≤ R) : ∃ n v u, word R 11 n v u := by
  obtain ⟨n,a,b,pos,pa,pb,ha,hb,tr,cc,loss⟩ := Marsh.eleven (r:=R) (by omega)
  let v := fun i => (a i).toNat
  let u := fun i => (b i).toNat
  have va (i) : (v i : Int) = a i := Int.toNat_of_nonneg (by have := ha i; omega)
  have ub (i) : (u i : Int) = b i := Int.toNat_of_nonneg (by have := hb i; omega)
  refine ⟨n,v,u,pos,fun i => congrArg Int.toNat (pa i),fun i => congrArg Int.toNat (pb i),?_,?_,?_,?_,?_⟩
  · intro i
    have := va i
    have := ha i
    omega
  · intro i
    have := ub i
    have := hb i
    omega
  · intro i
    have := tr i
    have := va i
    have := va (i+1)
    have := va (i+2)
    have := ub (i+1)
    omega
  · intro i
    obtain ⟨m,h⟩ := cc i
    apply toContact (k:=m) (by have := va (i+1); have := ha (i+1); omega)
      (by have := ub (i+1); have := hb (i+1); omega)
    simp only [va,ub]
    exact h
  · apply Int.ofNat_lt.mp
    rw [castSum, show (fun i => (v i:Int)) = a from funext va,Int.natCast_mul,Int.natCast_mul]
    rw [Int.mul_comm 11] at loss
    exact loss

end E612.ScopeAudit

#check @E612.ScopeAudit.eleven
#print axioms E612.ScopeAudit.trunc
#print axioms E612.ScopeAudit.castSum
#print axioms E612.ScopeAudit.toContact
#print axioms E612.ScopeAudit.eleven
