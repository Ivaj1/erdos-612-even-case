import Odd.StillCheck

/-! Kernel evaluation by consuming one packed label at a time. -/
namespace E612.Odd.Mesh.Still.Slots
open E612.Words Fast
variable {p : Params}
def slots (s maxv : ℕ) : ℕ → ℕ → ℕ
 | 0,_ => 0
 | k+1,x => min maxv (x % 65536) + (slots s maxv k (x >>> 16) <<< (24*s))
def head (T : Data p) (j l : ℕ) :=
  let v := T.block (src p j l) (2*j+l%2)
  assemble p.cap (fun _ => 1) p.cap * slots 1 p.budget p.cap (v % (1 <<< (16*p.cap)))
def tail (T : Data p) (j l : ℕ) :=
  let v := T.block j l
  ones p.cap * slots p.cap p.budget p.cap (v % (1 <<< (16*p.cap)))
def cell2 (T : Data p) (j l : ℕ) : Bool :=
  let d := T.rise j l
  let a := head T j l + C p (p.t*d)
  let z := tail T j l + Y p*d + down p.cap (fun k => bonus p (k+1))
  Nat.beq (C p H &&& take p j l &&& ge (size p) a z) 0

theorem assemble_succ (s n : ℕ) (g : ℕ → ℕ) :
    assemble s g (n+1) = g 0 + (assemble s (fun i => g (i+1)) n <<< (24*s)) := by
  induction n with
  | zero => simp [assemble,Nat.shiftLeft_eq]
  | succ n ih =>
    rw [assemble,ih]
    conv_rhs => rw [assemble]
    simp only [Nat.shiftLeft_eq,show 24*(s*(n+1))=24*(s*n)+24*s by ring,pow_add]
    ring

theorem slots_eq (s m n x : ℕ) :
    slots s m n x = assemble s (fun i => min m (read x i)) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [slots,ih,assemble_succ]
    have eq : ∀ i, read (x >>> 16) i = read x (i+1) := by
      intro i
      unfold read
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul,← pow_add,show 16+16*i=16*(i+1) by ring]
    simp only [eq,show read x 0 = x % 65536 by simp [read]]

theorem slots_short (s m n x : ℕ) :
    slots s m n (x % (1 <<< (16*n))) = assemble s (fun i => min m (read x i)) n := by
  have eq : ∀ i < n, read (x % (1 <<< (16*n))) i = read x i := by
    intro i hi
    have d : 65536 ∣ 2^(16*(n-i)) := by
      exact pow_dvd_pow (2:ℕ) (show 16 ≤ 16*(n-i) by omega)
    unfold read
    rw [Nat.shiftLeft_eq,one_mul,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      show 2^(16*n)=2^(16*i)*2^(16*(n-i)) by rw [← pow_add,show 16*i+16*(n-i)=16*n by omega],
      Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d]
  rw [slots_eq]
  suffices ∀ k ≤ n, assemble s (fun i => min m (read (x % (1 <<< (16*n))) i)) k =
      assemble s (fun i => min m (read x i)) k from this n le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => rw [assemble,assemble,eq k (by omega),ih (by omega)]

theorem assemble_times (s n x : ℕ) (g : ℕ → ℕ) :
    assemble s (fun i => x*g i) n = x*assemble s g n := by
  induction n with
  | zero => simp [assemble]
  | succ n ih =>
    rw [assemble,assemble,ih,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    ring

theorem head_eq (T : Data p) (j l : ℕ) : head T j l = headWord T j l := by
  simp only [head,headWord,across]
  rw [slots_short,mul_comm,← assemble_times]
  simp only [mul_one]
  rfl

theorem tail_eq (T : Data p) (j l : ℕ) : tail T j l = tailWord T j l := by
  simp only [tail,tailWord,down]
  rw [slots_short,← assemble_times]
  rfl

theorem cell_eq (T : Data p) (j l : ℕ) : cell2 T j l = Still.cell T j l := by
  unfold cell2 Still.cell
  simp only [head_eq,tail_eq]

def row (T : Data p) (j : ℕ) : Bool :=
  loop (fun i => Nat.beq (T.v i j) (T.v j (2*p.n-i-j)) &&
    Nat.ble (p.low+T.v i j) (p.den+T.v i (j+1))) p.n &&
  loop (fun l => cell2 T j l) (width p j)

theorem row_eq (T : Data p) (j : ℕ) : row T j = Still.row T j := by
  unfold row Still.row
  simp only [cell_eq]

end E612.Odd.Mesh.Still.Slots
