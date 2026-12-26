import Odd.BeamPack
import Layer.Words

/-!
Parallel verification of prices on a diagonal segment. A stream contains two
12-bit differences per 24-bit lane. One multiplication recovers all prefix
sums. The two comparisons test the even and odd positions separately.
-/
namespace E612.Odd.Cross.Strip.Fixed.Scan
open E612.Words Finset
set_option maxHeartbeats 3200000
variable {n i a b x z p q w L R : ℕ}

def acc (f : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range (i+1), f j

theorem conv (n : ℕ) (f : ℕ → ℕ) :
    ∃ k, pack n f * ones n = pack n (acc f) + B^n*k := by
  induction n generalizing f with
  | zero => exact ⟨0,by simp [pack]⟩
  | succ n ih =>
    let g (j : ℕ) := f (j+1)
    obtain ⟨k,h⟩ := ih g
    have e : acc f = fun j => f 0 + (if j=0 then 0 else acc g (j-1)) := by
      funext j
      cases j with
      | zero => simp [acc]
      | succ j =>
        change ∑ i ∈ range (j+1+1), f i = _
        rw [sum_range_succ']
        simp [acc,g,add_comm]
    have eq : pack (n+1) (acc f) = ones (n+1) * f 0 + B * pack n (acc g) := by
      rw [e,pack_add,pack_const,pack]
      simp
    have on : ones (n+1) = ones n + B^n := by
      rw [← pack_ones,pack,pack_ones]
      have hp := ones_equation n
      rw [pack_ones] at hp
      unfold B at *
      omega
    refine ⟨k+pack n g,?_⟩
    rw [eq,pack]
    change (f 0 + B*pack n g)*_ = _
    rw [on,pow_succ]
    linear_combination B*h

structure Stream where
  start : ℕ
  code : ℕ

namespace Stream
variable (s : Stream)

def lo (n : ℕ) := cut n 4095 s.code
def hi (n : ℕ) := cut n 4095 (s.code >>> 12)
def inc (n i : ℕ) := dig (s.lo n) i + dig (s.hi n) i
def full (n : ℕ) := ((s.lo n+s.hi n)*ones n) % (1 <<< (24*n))
def lane (n i : ℕ) (odd : Bool) :=
  s.start + (acc (s.inc n) i - if odd then 0 else dig (s.hi n) i)
def word (n : ℕ) (odd : Bool) :=
  ones n*s.start + (s.full n - if odd then 0 else s.hi n)

theorem bound (hn : n≤512) (lt : i<n) : acc (s.inc n) i ≤ 4193280 := by
  have v : ∀ j < i+1, s.inc n j ≤ 8190 := by
    intro j lj
    have l : j<n := by omega
    exact Nat.add_le_add (cut_le _ (by decide : 4095<B) l) (cut_le _ (by decide : 4095<B) l)
  have f := sum_le_sum (s:=range (i+1)) (f:=s.inc n) (g:=fun _ => 8190)
    (fun j hj => v j (mem_range.mp hj))
  simp only [sum_const,card_range,smul_eq_mul] at f
  unfold acc;omega

theorem hasFull (hn : n≤512) : Has n (s.full n) (acc (s.inc n)) := by
  obtain ⟨k,e⟩ := conv n (s.inc n)
  have h : pack n (s.inc n) = s.lo n+s.hi n :=
    (has_cut _ _ (by decide : 4095<B)).add (has_cut _ _ (by decide : 4095<B))
  have small : ∀ j<n, acc (s.inc n) j < B := by
    intro j hj
    exact lt_of_le_of_lt (s.bound hn hj) (by decide)
  unfold Has full
  rw [←h,e,shift_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (pack_lt small)]

theorem hasWord (hn : n≤512) (odd : Bool) : Has n (s.word n odd) (fun i => s.lane n i odd) := by
  apply (Has.const n s.start).add
  cases odd
  · have eq : (fun i => acc (s.inc n) i - dig (s.hi n) i + dig (s.hi n) i) = acc (s.inc n) := by
      funext i
      unfold acc
      rw [sum_range_succ]
      simp only [inc]
      omega
    have h : pack n (fun i => acc (s.inc n) i - dig (s.hi n) i) + s.hi n = s.full n := by
      have v := pack_add n (fun i => acc (s.inc n) i - dig (s.hi n) i) (dig (s.hi n))
      rw [eq,show pack n (dig (s.hi n)) = s.hi n from has_cut _ _ (by decide : 4095<B)] at v
      exact v.symm.trans (s.hasFull hn)
    simp only [Bool.false_eq_true,ite_false]
    exact (Nat.eq_sub_of_add_eq h)
  · simpa [Has] using s.hasFull hn

/-- A common shift of all prices has no effect on a comparison. -/
def price (n a i : ℕ) (odd : Bool) : ℚ :=
  ((s.lane n i odd:ℚ) - 1048576 - 2048*(2*(i:ℚ)+1+(if odd then 1 else 0)))/(2*a)
end Stream

variable (s t : Stream)

def test (n u v : ℕ) (odd : Bool) : Bool :=
  ones n*H &&& ge n (t.word n odd + ones n*u) (s.word n odd + ones n*v) == 0

def check (n a p q w : ℕ) : Bool :=
  let u := 2*(a*27+(q-9))
  let v := 2*a*(p+q+w)+1
  n≤512 && s.start≤2097152 && t.start≤2097152 && u≤1048576 && v≤1048576 &&
    test s t n u v false && test s t n u v true

theorem sound (h : check s t n a p q w = true) (lt : i<n) (odd : Bool) :
    t.lane n i odd + 2*(a*27+(q-9)) ≤ s.lane n i odd + 2*a*(p+q+w) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn,hs⟩,ht⟩,hu⟩,hv⟩,e⟩,o⟩ := h
  have b : test s t n (2*(a*27+(q-9))) (2*a*(p+q+w)+1) odd = true := by
    cases odd;exact e;exact o
  have m := (flag_ge ((t.hasWord hn odd).add (Has.const n (2*(a*27+(q-9)))))
    ((s.hasWord hn odd).add (Has.const n (2*a*(p+q+w)+1)))
    (by intro j hj;have := t.bound hn hj;unfold Stream.lane H;omega)
    (by intro j hj;have := s.bound hn hj;unfold Stream.lane H;omega) lt).not.mp
      (clear (eq_of_beq b) lt)
  omega

/-- At each index the same shift in the two streams cancels. No trust
in the producer's choice of the bias or the two lists of differences. -/
theorem paid {G : ℕ → ℕ → ℚ} (ha : 0<a) (h : check s t n a p q w = true)
    (lt : i<n) (odd : Bool) (hs : G x L = s.price n a i odd)
    (ht : G R z = t.price n a i odd) : Paid G a x L R z p q w := by
  have v : (t.lane n i odd:ℚ) + 2*(a*27+(↑(q-9:ℕ):ℚ)) ≤
      s.lane n i odd + 2*a*((p:ℚ)+q+w) := by
    exact_mod_cast sound s t h lt odd
  unfold Paid
  rw [hs,ht]
  unfold Stream.price
  have nz : (0:ℚ)<a := by exact_mod_cast ha
  field_simp
  linarith

def Covers (G : ℕ → ℕ → ℚ) (a x L R z p q w : ℕ) :=
  ∃ (s t : Stream) (n i : ℕ) (odd : Bool), check s t n a p q w = true ∧
    i<n ∧ G x L = s.price n a i odd ∧ G R z = t.price n a i odd

theorem covered_paid {G : ℕ → ℕ → ℚ} (ha : 0<a)
    (inc : Covers G a x L R z p q w) :
    Paid G a x L R z p q w := by
  obtain ⟨s,t,n,i,o,v,l,g,h⟩ := inc
  exact paid s t ha v l o g h

theorem automatic {G : ℕ → ℕ → ℚ} (h : Smooth G) (f : Front a b x z q p w)
    (tiny : a*cap p q w+100*(a*27+(q-9)) ≤ 100*a*(p+q+w)) :
    Paid G a x (z+p-q) (x+w-q) z p q w := by
  have pm := (least_pos x z q (den a b x z q)).2
  have wm := (least_pos z x q (den a b x z q)).2
  have hp := f.pm
  have hw := f.wm
  have hi := h.jump (x:=x) (z:=z) (L:=z+p-q) (R:=x+w-q) (q:=q) (p:=p) (w:=w)
    ⟨by omega,f.xp,f.zp,by omega⟩ (by omega) (by omega)
  have cost : (a:ℚ)*cap p q w+100*(a*27+(↑(q-9:ℕ):ℚ)) ≤
      100*a*((p:ℚ)+q+w) := by exact_mod_cast tiny
  unfold Paid
  linarith only [cost,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℚ) a)]

/-- The scan replaces only the price difference tests. Geometry, coverage
and the other obligations are explicit, even when reusing the same stream. -/
theorem claim {G : ℕ → ℕ → ℚ} {r d : ℕ} (ha : 193≤a) (l : a≤r) (k : r≤b)
    (hd : d=9*(3*r-1)) (h : Smooth (half G))
    (size : ∀ {x L}, L ≤ x → 8*|half G x L| ≤ max 0 (reach a (degree a) x L-17))
    (all : ∀ {x z q p w}, z ≤ x → Front a b x z q p w →
      Covers (half G) a x (z+p-q) (x+w-q) z p q w ∨
      a*cap p q w+100*(a*27+(q-9)) ≤ 100*a*(p+q+w)) :
    Claim r d := by
  have e : Reduced a b G := by
    refine ⟨fun i j => h.hor i j,fun {i j} a b => h.diag (by omega) a,size,?_⟩
    intro x z q p w e f
    rcases all e f with c|v
    · exact covered_paid (by omega) c
    · exact automatic h f v
  exact (expand e).claim ha l k hd

end E612.Odd.Cross.Strip.Fixed.Scan
