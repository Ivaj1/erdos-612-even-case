import Odd.DirectCheck

/-! C11 potentials on a triangular array. Each check uses the actual digits
of the certificate. No relation between the three copies is assumed. -/
namespace E612.Odd.Table.Credit
open Words
variable (T : Table)

def ht (i : ℕ) := cut T.N 65535 (T.hint i 0)
def adj (i u : ℕ) := cut T.N 255 (T.cost i u)
def stepX (i n a : ℕ) := cut T.N 65535
  (if i = 0 then a >>> (24*n)
   else if i = 1 then a >>> (24*(T.R*n))
   else a <<< (24*((T.R+1)*n)))
def stepY (i a : ℕ) := cut T.N 65535
  (if i = 0 then a >>> (24*(T.R+1))
   else if i = 1 then a <<< (24*1)
   else a <<< (24*T.R))

def walls (K B i : ℕ) : Bool :=
  let mask := ge T.N (T.C i) (T.const T.R) &&&
    ge T.N (T.C (next i)) (T.const T.R) &&&
    ge T.N (T.const (3*T.R)) (T.S i + T.const 1)
  let h := ht T i
  let v := stepY T i h + T.const (K+1)
  T.empty (mask &&& ge T.N h v) &&
  T.empty (mask &&& ge T.N (stepX T i 1 h) v) &&
  T.empty (ge T.N (h + T.const (B + K*T.h))
    (ht T (next i) + T.const (K*T.U+1)))

def legal (i u w : ℕ) :=
  ge T.N (T.const (T.R*w + T.R*u + T.k*u*w))
    (T.C i*w + T.C (next i)*u)

def row (K B i w : ℕ) : Bool :=
  T.empty (ge T.N (adj T i w) (T.const (B+1))) &&
  (w == T.U ||
  let dest := T.target i w &&&
    ge T.N (T.const (T.R+T.k*w)) (T.C (next i) + T.const 1)
  let src := ht T i + T.const (K*T.h)
  let n := T.U-w
  let dst := stepX T i n (ht T (next i)) + stepX T i n (adj T (next i) w) +
     T.const (K*w+1)
  (List.range T.U).all fun a =>
    let u := a+1
    T.empty ((if u = T.U then dest else dest &&& legal T i u w) &&&
      ge T.N (src + adj T i u) dst))

structure Checked (K B : ℕ) : Prop where
  size : Four.shape T = true
  grid : T.grid = true
  param : 0 < K ∧ K ≤ 64 ∧ B ≤ 255 ∧ 0 < T.U
  boundary : ∀ i < 3, walls T K B i = true
  rows : ∀ i < 3, ∀ w < T.U, row T K B i (w+1) = true

end E612.Odd.Table.Credit
