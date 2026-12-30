import AlderEight
import AspenEight
import AspenLimit
import SpruceNine

/- Explicit interfaces for the word theorems. No graph imports or external data. -/
namespace E612.HeightAudit
open HalfCore
set_option maxHeartbeats 1800000

variable {a u : Seq} {r : Int} {n : Nat}

theorem pairs (hr : 200 ≤ r) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 < u i)
    (tr : ∀ i, a i + a (i+1) + a (i+2) = 24*r-8 + u (i+1))
    (p : ∀ i, a i*u (i+1) + a (i+1)*u i ≤ 2*r*u i*u (i+1)) :
    8*r*n ≤ total a 0 n := by
  exact Aspen.byPairs hr ⟨Or.inr (Or.inl rfl),by omega,ha,fun i => hu (i+1),
    fun i => by have := tr i; omega,p⟩ pa pu

theorem relaxed250 (hr : 250 ≤ r) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 < u i)
    (tr : ∀ i, a i + a (i+1) + a (i+2) = 24*r-8 + u (i+1))
    (p : ∀ i, a i*u (i+1) + a (i+1)*u i ≤ 2*r*u i*u (i+1)) :
    8*r*n ≤ total a 0 n := by
  exact Alder.byPairs hr ⟨Or.inr (Or.inl rfl),by omega,ha,fun i => hu (i+1),
    fun i => by have := tr i; omega,p⟩ pa pu

theorem equality (r : Int) (n : Nat) :
    total (fun _ => 8*r) 0 n = 8*r*n ∧
    (8*r+8*r+8*r = 24*r-8+8) ∧ (8*r*8+8*r*8 = 2*r*8*8) := by
  have v (i : Nat) : total (fun _ => 8*r) i n = 8*r*n := by
    induction n generalizing i with
    | zero => simp [total]
    | succ k ih => rw [total,ih,Int.natCast_add]; grind
  exact ⟨v 0, by omega, by omega⟩

-- Nat subtraction on the two side claims is the positive part over Int.
def contact (k x y z p q w : Nat) :=
  let m := (y-1)/q+1
  m ≤ k ∧ y + (x-(k-m)*p) + (z-(k-m)*w) ≤ m*q

theorem trunc (x v : Nat) : ((x-v:Nat):Int) = max 0 ((x:Int)-v) := by omega

theorem convert {R x y z p q w : Nat} (py : 0 < y) (pq : 0 < q)
    (c : contact (2*R) x y z p q w) :
    ∃ k, Contact R x y z p q w k := by
  let l := (y-1)/q
  let m := l+1
  change m ≤ 2*R ∧ y + (x-(2*R-m)*p) + (z-(2*R-m)*w) ≤ m*q at c
  have lo : l*q < y := by have : l*q ≤ y-1 := Nat.div_mul_le_self _ _; omega
  have hi : y ≤ m*q := by
    have := Nat.lt_mul_div_succ (y-1) pq
    rw [Nat.mul_comm q] at this
    change y-1 < m*q at this
    omega
  have v := Int.ofNat_le.mpr c.2
  rw [Int.natCast_add, Int.natCast_add, trunc, trunc, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_mul, Int.ofNat_sub c.1, Int.natCast_mul] at v
  refine ⟨(m:Int),?_,?_,?_,?_⟩
  · have f := Int.ofNat_lt.mpr lo
    rw [Int.natCast_mul] at f
    rw [show (m:Int)-1 = l by omega]; exact f
  · exact (Int.natCast_mul m q) ▸ Int.ofNat_le.mpr hi
  · omega
  · exact v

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

-- These are the natural-number fields provided by Scalar.Word and Word.contacts.
theorem words {R : Nat} {v e : Nat → Nat} (hr : 200 ≤ R) (pos : 0 < n)
    (pa : ∀ i, v (i+n) = v i) (pu : ∀ i, e (i+n) = e i)
    (ha : ∀ i, 0 < v i) (hu : ∀ i, 0 < e i)
    (tr : ∀ i, v i + v (i+1) + v (i+2) = 8*(3*R-1) + e (i+1))
    (cc : ∀ i, contact (2*R) (v i) (v (i+1)) (v (i+2)) (e i) (e (i+1)) (e (i+2))) :
    R*8*n ≤ sumNat v n := by
  have ok : Checks R (fun i => v i) (fun i => e i) :=
    fun i => convert (ha (i+1)) (hu (i+1)) (cc i)
  have out := Aspen.eight (r:=R) (aa:=fun i => (v i : Int)) (uu:=fun i => (e i : Int)) (by omega) pos
    (fun i => congrArg Int.ofNat (pa i)) (fun i => congrArg Int.ofNat (pu i))
    (fun i => by have := ha i; omega) (fun i => by have := hu i; omega)
    (fun i => by have := tr i; omega) ok
  apply Int.ofNat_le.mp
  rw [castSum,Int.natCast_mul,Int.natCast_mul,Int.mul_comm (R:Int) (8:Nat)]
  exact out

theorem below200 :
    8*150*9 < total Aspen.exampleA 0 9 ∧
    Aspen.price 150 (Aspen.exampleA 6) (Aspen.exampleA 5) -
      Aspen.price 150 (Aspen.exampleA 3) (Aspen.exampleA 2) >
      14850000000 * Harbor.cost 8 150 (Aspen.exampleU 3) (Aspen.exampleU 4) (Aspen.exampleU 5) := by
  have := Aspen.surplus
  have := Aspen.obstacle.2.2
  omega

open Spruce

def stop (A B : Rates) : Rates
  | 0 => A 0
  | i+1 => max (A (i+1)) (high B i)

theorem minmax (A B : Rates) (h : Nat) (top : A h ≤ B h) :
    value A B h = low (stop A B) h := by
  have up : value A B h ≤ low (stop A B) h := by
    obtain ⟨j,hj,hv⟩ := lowAt (stop A B) h
    rw [hv]
    apply (cut top).mpr
    refine ⟨j,hj,?_,?_⟩
    · cases j <;> rw [stop] <;> grind
    · intro i hi
      cases j with
      | zero => omega
      | succ j => have := leHigh B (show i≤j by omega); rw [stop]; grind
  have down : low (stop A B) h ≤ value A B h := by
    obtain ⟨j,hj,s,t⟩ := (cut top (z:=value A B h)).mp (by grind)
    have w := lowLe (stop A B) hj
    cases j with
    | zero => rw [stop] at w; grind
    | succ j =>
      obtain ⟨i,k,g⟩ := highAt B j
      have := t i (by omega)
      rw [stop,g] at w
      grind
  grind


theorem alderSplit (b : Int) (i j : Nat) :
    Alder.climb b (i+j) = Alder.climb (Alder.climb b i) j := by
  induction j with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, Alder.climb, Alder.climb, ih]

theorem alderClimb : Alder.climb 0 47 = 180027 := by
  rw [show 47 = 8+39 by decide, alderSplit, Alder.cell0]
  rw [show 39 = 8+31 by decide, alderSplit, Alder.cell1]
  rw [show 31 = 8+23 by decide, alderSplit, Alder.cell2]
  rw [show 23 = 8+15 by decide, alderSplit, Alder.cell3]
  rw [show 15 = 8+7 by decide, alderSplit, Alder.cell4]
  exact Alder.cell5

theorem aspenSplit (b : Int) (i j : Nat) :
    Aspen.climb b (i+j) = Aspen.climb (Aspen.climb b i) j := by
  induction j with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, Aspen.climb, Aspen.climb, ih]

theorem aspenClimb : Aspen.climb 0 67 = 180903 := by
  rw [show 67 = 8+59 by decide, aspenSplit, Aspen.cell0]
  rw [show 59 = 8+51 by decide, aspenSplit, Aspen.cell1]
  rw [show 51 = 8+43 by decide, aspenSplit, Aspen.cell2]
  rw [show 43 = 8+35 by decide, aspenSplit, Aspen.cell3]
  rw [show 35 = 8+27 by decide, aspenSplit, Aspen.cell4]
  rw [show 27 = 8+19 by decide, aspenSplit, Aspen.cell5]
  rw [show 19 = 8+11 by decide, aspenSplit, Aspen.cell6]
  rw [show 11 = 8+3 by decide, aspenSplit, Aspen.cell7]
  exact Aspen.cell8

end E612.HeightAudit

#check @E612.HeightAudit.pairs
#print axioms E612.HeightAudit.pairs
#check @E612.HeightAudit.relaxed250
#print axioms E612.HeightAudit.relaxed250
#check @E612.HeightAudit.equality
#print axioms E612.HeightAudit.equality
#check @E612.HeightAudit.trunc
#print axioms E612.HeightAudit.trunc
#check @E612.HeightAudit.convert
#print axioms E612.HeightAudit.convert
#check @E612.HeightAudit.castSum
#print axioms E612.HeightAudit.castSum
#check @E612.HeightAudit.words
#print axioms E612.HeightAudit.words
#check @E612.HeightAudit.below200
#print axioms E612.HeightAudit.below200
#check @E612.HeightAudit.minmax
#print axioms E612.HeightAudit.minmax
#check @E612.HeightAudit.alderSplit
#print axioms E612.HeightAudit.alderSplit
#check @E612.HeightAudit.alderClimb
#print axioms E612.HeightAudit.alderClimb
#check @E612.HeightAudit.aspenSplit
#print axioms E612.HeightAudit.aspenSplit
#check @E612.HeightAudit.aspenClimb
#print axioms E612.HeightAudit.aspenClimb
