import Odd.MeshCheck
import Layer.Words

/-! Block packing. One lane for each incoming/outgoing excess pair.
All arithmetic below uses ordinary Nat reduction. -/
namespace E612.Odd.Mesh.Fast
open E612.Words

def assemble (size : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => assemble size g i + (g i <<< (24*(size*i)))

theorem pack_append (m n : ℕ) (g : ℕ → ℕ) :
    pack (m+n) g = pack m g + B^m * pack n (fun i => g (m+i)) := by
  induction m generalizing g with
  | zero => simp [pack]
  | succ m ih =>
    rw [Nat.succ_add,pack,ih,pack,Nat.pow_succ',mul_add,mul_assoc,add_assoc]
    simp only [Nat.succ_add,Nat.add_succ]

theorem assemble_eq (s n : ℕ) (g f : ℕ → ℕ)
    (h : ∀ i < n, g i = pack s (fun j => f (s*i+j))) :
    assemble s g n = pack (s*n) f := by
  induction n with
  | zero => simp [assemble,pack]
  | succ n ih =>
    rw [assemble,ih (fun i hi => h i (by omega)),h n (by omega),Nat.mul_succ,pack_append,
        Nat.shiftLeft_eq,show 2^(24*(s*n))=B^(s*n) by simp only [B,Nat.pow_mul],mul_comm _ (B^_)]

def across (s : ℕ) (g : ℕ → ℕ) :=
  let v := assemble 1 g s
  assemble s (fun _ => v) s

def down (s : ℕ) (g : ℕ → ℕ) := assemble s (fun w => ones s * g w) s

theorem across_has (s : ℕ) (g : ℕ → ℕ) :
    Has (s*s) (across s g) (fun i => g (i%s)) := by
  unfold Has across
  symm
  apply assemble_eq
  intro i hi
  have eq : assemble 1 g s = pack s g := by
    simpa only [one_mul] using assemble_eq 1 s g g (by intros; simp [pack])
  rw [eq]
  apply Nat.le_antisymm <;> apply pack_mono <;> intro k hk <;>
    simp [Nat.mod_eq_of_lt hk]

theorem down_has (s : ℕ) (g : ℕ → ℕ) :
    Has (s*s) (down s g) (fun i => g (i/s)) := by
  unfold Has down
  symm
  apply assemble_eq
  intro i hi
  rw [← pack_const]
  apply Nat.le_antisymm <;> apply pack_mono <;> intro k hk <;>
    rw [add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < s),Nat.div_eq_of_lt hk,zero_add]

end E612.Odd.Mesh.Fast
