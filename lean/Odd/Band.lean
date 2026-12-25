import Odd.Dilate

/-! Keep the strict one-step rounding error for every rank in a band.
The table is shared by the entire band. -/
namespace E612.Odd.Table.Band
open Dilate Words

def allow (lo hi s t w v : ℕ) : Bool :=
  let m := (v:ℤ)-3*(s:ℤ)*t
  let a := (s:ℤ)*((w:ℤ)-t)
  decide (min (lo*(m-1)) (hi*(m-1)) < a ∧
    a < max (lo*(m+1)) (hi*(m+1)))

def row (T : Table) (lo hi i w : ℕ) : Bool :=
  T.empty (ge T.N (T.A i w) (T.const (T.M+1))) &&
  (List.range T.U).all (upper T i w) &&
  (List.range (count T w)).all fun l =>
    !allow lo hi (T.k/2) (T.h/2) w (start T w+l) || lower T i w l

structure Checked (T : Table) (lo hi : ℕ) : Prop where
  size : Four.shape T = true
  grid : T.grid = true
  rows : ∀ i < 3, ∀ w < T.U, row T lo hi i (w+1) = true

end E612.Odd.Table.Band
