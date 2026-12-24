import Odd.GridCheck

/-! A triangular grid certificate, with a natural-number inner loop.
Rows index the middle coordinate. The stored cutoff certifies a lower
bound on the incoming excess. No correctness of the solver is assumed. -/
namespace E612.Odd.Mesh

def loop (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && loop f n

theorem atIndex {f : ℕ → Bool} {i n : ℕ} (h : loop f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loop,Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

structure Params where
  n : ℕ
  t : ℕ
  cap : ℕ
  den : ℕ
  low : ℕ
  rank : ℕ
  h : ℕ

structure Data (p : Params) where
  vertices : ℕ → ℕ
  labels : ℕ → ℕ
  cuts : ℕ → ℕ

variable {p : Params}

def Params.budget (p : Params) := (p.cap-p.t)*p.low

def read (n i : ℕ) := (n >>> (16*i)) % 65536
def Data.v (T : Data p) (i j : ℕ) := read (T.vertices (i%p.n)) (j%p.n)
def Data.rise (T : Data p) (j l : ℕ) :=
  p.den+T.v (j+l%2) (l/2+1)-T.v (j+l%2) (l/2)
def src (p : Params) (j l : ℕ) := p.n-1-j-l/2-l%2
def width (p : Params) (j : ℕ) := 2*p.n-1-2*j

def ok (p : Params) (a b z : ℕ) : Bool :=
  Nat.ble (3*p.t*a) (2*p.n*b) ||
  Nat.ble ((3*p.t*3*p.rank+3*p.h)*a) (2*p.n*b*3*p.rank+p.h*p.n*z)

def pair (p : Params) (j l u w : ℕ) :=
  ok p (src p j l*w+j*u+l%2*(w-(w-u))) (u*w) (w+u)

def Data.block (T : Data p) (i l : ℕ) := (T.labels i) >>> (16*p.cap*l)
def Data.cut (T : Data p) (j l w : ℕ) := read (T.cuts j) (l*p.cap+w-1)
def entry (a u : ℕ) := read a (u-1)
def Data.g (T : Data p) (i l u : ℕ) :=
  min p.budget (entry (T.block i l) u)
def Data.source (T : Data p) (j l u : ℕ) := T.g (src p j l) (2*j+l%2) u

def jump (p : Params) (l w a : ℕ) :=
  if p.t < w then l+a else if w < p.t then l-a else l

def Data.edge (T : Data p) (j l w : ℕ) : Bool :=
  if ok p j w 1 then
    let u := T.cut j l w
    let g := T.source j l u
    ((Nat.beq u 1) || (Nat.ble 2 u && Nat.ble u p.cap && Nat.ble 1 (src p j l) &&
      !(pair p j l (u-1) w))) &&
    loop (fun a =>
      let y := jump p l w a
      if (p.t ≤ w ∨ a ≤ l) ∧ y < width p j then
        loop (fun b =>
          let d := T.rise j (jump p l w b)
          Nat.ble (g+p.t*d) (T.g j y w+w*d)) (a+1)
      else true) 3
  else true

def Data.row (T : Data p) (j : ℕ) : Bool :=
  loop (fun i => Nat.beq (T.v i j) (T.v j (2*p.n-i-j)) &&
    Nat.ble (p.low+T.v i j) (p.den+T.v i (j+1))) p.n &&
  loop (fun l =>
    let a := T.block (src p j l) (2*j+l%2)
    Nat.beq (entry a p.cap) 0 &&
    loop (fun u => Nat.ble (entry a (u+2)) (entry a (u+1))) (p.cap-1) &&
    loop (fun w => T.edge j l (w+1)) (p.cap-1)) (width p j)

def Data.Checked (T : Data p) := ∀ j < p.n, T.row j = true

theorem startRows {T : Data p} : ∀ j : ℕ, j < 0 → T.row j = true := by omega
theorem nextRow {T : Data p} {n : ℕ} (h : ∀ j : ℕ, j < n → T.row j = true)
    (e : T.row n = true) : ∀ j : ℕ, j < n+1 → T.row j = true :=
  Nat.forall_lt_succ_right.mpr ⟨h,e⟩

end E612.Odd.Mesh
