import Odd.KeelCode
/-! The reciprocal product supplies only a trial integer. Every choice is
safe because an overestimate sets the first flag of the disjunction. -/
namespace E612.Odd.Keel.Low
open E612.WideWords
local notation "ℕ" => Nat
set_option maxHeartbeats 4000000

def guess (n x off p : Nat) :=
  cut n 2047 (((x + onesAt n (off+p-1))*((65535+p)/p)) >>> 16)

def contact (n x z u v a p q : Nat) :=
  if p ≤ q then
    let t := guess n x u p
    ge n (t*p) (x+onesAt n (u+p)) |||
    ge n (z+onesAt n (v+plus a a q)) (t*(q-p)+onesAt n (minus a a q))
  else ones n*H

def bound12 (n a V bound co : Nat) : Bool :=
  blank n (ge n V (onesAt n 524289) &&&
    ge n (V*12+co*a) (onesAt n (12*524288+bound*a+1))) &&
  blank n (ge n (onesAt n 524287) V &&&
    ge n (onesAt n (12*524288)+co*a) (V*12+onesAt n (bound*a+1)))

def walls (T : Board) (a b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let v := T.V n 0
  bound12 n a v (28*a-44) ((x+y)*2) &&
  bound12 n a v (27*a-35) (x*2+y) &&
  bound12 n a v (27*a-35) (x+y*2)

def testPage (s : Stream) (a b k : ℕ) :=
  let T := s.frame b (rows*k)
  valid T b && walls T a b && grad T a b

def pages (s : Stream) (a b : ℕ) :=
  (List.range ((width b+127)/128)).all (testPage s a b)

def capR (p q w : ℕ) :=
  let n := min (q-p) (q-w)
  51*((p-q)+(w-q)) + 43*((q-p-n)+(q-w-n)) + 23*n

def freeR (a p q w : ℕ) := a*capR p q w + 100*(27*a+fee q) ≤ 100*a*(p+q+w)
instance (a p q w : ℕ) : Decidable (freeR a p q w) := by unfold freeR;infer_instance

def sharpR (T : Board) (a b : ℕ) : Bool :=
  let n := span b
  let x := T.X n
  let y := T.Y n
  let m := ge n x (onesAt n 1) &&& ge n y (onesAt n 1) &&&
    ge n (onesAt n (width b-2)) x &&& ge n (onesAt n (width b-2)) y
  let v := T.V n 0
  let r := T.V n 1
  let u := T.V n (width b)
  blank n (m &&& ge n r (v+onesAt n (51*a/100+1))) &&
  blank n (m &&& ge n v (r+onesAt n (43*a/100+1))) &&
  blank n (m &&& ge n v (u+onesAt n (51*a/100+1))) &&
  blank n (m &&& ge n u (v+onesAt n (43*a/100+1))) &&
  blank n (m &&& ge n u (r+onesAt n (23*a/100+1)))


def SharpR (s : Stream) (a b : ℕ) :=
  (List.range ((width b+127)/128)).all (fun k => sharpR (s.frame b (rows*k)) a b) = true

def stripe (s : Stream) (a b p q w lo len : ℕ) : Bool :=
  let n := len*width b
  let A := axes b
  let i := A.X n
  let j := A.Y n
  let l := s.read b 0 (lo+p-q)
  let r := s.read b (width b+w-q) (lo-1)
  let den := i+j+onesAt n (plus a b q+lo)
  let k := minus a b q
  let bad := (l &&& r &&&
    ge n (den*p) (i*q+onesAt n (k*p)) &&&
    ge n (den*w) (j*q+onesAt n (k*w+lo*q)) &&&
    ge n (cut n 1048575 r+onesAt n (a*27+fee q))
      (cut n 1048575 l+onesAt n (a*(p+q+w)+1)))

  blank n bad ||
    blank n (bad &&& contact n i j 0 lo a p q &&& contact n j i lo 0 a w q)
def check9 (s : Stream) (a b p q w : ℕ) :=
  let lo := first9 a b p q w
  let h := last9 a b p q w+1-lo
  (List.range ((h+119)/120)).all fun k =>
    stripe s a b p q w (lo+k*120) (min 120 (h-k*120))

section
def batch9R (s : Stream) (a b q lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all fun offset =>
    let n := offset+lo
    let p := n/36+1
    let w := n%36+1
    decide (freeR a p q w) || decide (¬ allowed a b p q w) || check9 s a b p q w

def Slice9R (s : Stream) (a b q lo hi : ℕ) : Prop :=
  ∀ n, lo≤n → n<hi →
    let p := n/36+1
    let w := n%36+1
    freeR a p q w ∨ ¬allowed a b p q w ∨ check9 s a b p q w = true

variable {s : Stream} {a b q i j k : ℕ}
theorem certify9R (h : batch9R s a b q i j = true) : Slice9R s a b q i j := by
  intro n l r
  have e := List.all_eq_true.mp h (n-i) (List.mem_range.mpr (by omega))
  simp only [show n-i+i=n by omega,Bool.or_eq_true,decide_eq_true_eq] at e
  exact or_assoc.mp e

theorem link9R (h : Slice9R s a b q i j) (t : Slice9R s a b q j k) : Slice9R s a b q i k := by
  intro n l r
  by_cases b : n < j
  · exact h n l b
  exact t n (by omega) r

def Full9R (s : Stream) (a b : ℕ) : Prop :=
  ∀ q, 7 ≤ q → q ≤ 32 → Slice9R s a b q 0 1296

end

end E612.Odd.Keel.Low
