import Odd.AdaptiveCollect
import Odd.MeshMasks
import Odd.StillSlots

/-! Broadcast a 35-entry word both horizontally and vertically. The latter
uses the diagonal of 36 copies of the input, with each copy 35 lanes long.
The missing 36th entry is the zero correction at the cap. -/
namespace E612.Odd.Adaptive
open E612.Words
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048
open E612.Odd.Mesh

theorem asm (s : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    assemble s g n = Fast.assemble s g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [assemble, Fast.assemble, ih]

theorem wide (s : ℕ) (g : ℕ → ℕ) :
    Has (s*s) (across s g) (fun i => g (i%s)) := by
  unfold across
  simp only [asm]
  exact Fast.across_has s g

theorem tall (s : ℕ) (g : ℕ → ℕ) :
    Has (s*s) (down s g) (fun i => g (i/s)) := by
  unfold down
  rw [asm]
  exact Fast.down_has s g

theorem tiled (f : ℕ → ℕ → ℕ) :
    Has 1296 (packed f) (fun k => f (u k) (w k)) := by
  unfold packed
  rw [asm]
  exact Fast.packed_has ⟨0,9,36,0,0,0,0⟩ f

theorem rep_mul (s n x : ℕ) :
    rep s n*x = Fast.assemble s (fun _ => x) n := by
  rw [rep,asm,mul_comm,← Mesh.Still.Slots.assemble_times]
  simp only [mul_one]

theorem const_blocks (s n x : ℕ) (g : ℕ → ℕ) (hx : Has s x g) :
    Has (s*n) (rep s n*x) (fun i => g (i%s)) := by
  unfold Has
  rw [rep_mul]
  symm
  apply Fast.assemble_eq
  intro i hi
  rw [← show pack s g = x from hx]
  apply Nat.le_antisymm <;> apply pack_mono <;> intro k hk <;>
    simp [Nat.mod_eq_of_lt hk]

theorem dig_cap (v : ℕ) : dig (lab v) 35 = 0 := by
  have hs : lab v < B^35 := by
    refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [← pack_const]
    apply pack_lt
    intros
    decide
  rw [dig_eq,Nat.div_eq_of_lt hs]
  rfl

theorem small (v : ℕ) : Has 35 (lab v) (dig (lab v)) :=
  has_cut 35 v (by decide : 1048575 < B)

theorem bound (v : ℕ) {i : ℕ} (hi : i < 36) : dig (lab v) i ≤ 1048575 := by
  by_cases e : i = 35
  · rw [e,dig_cap]; decide
  exact cut_le _ (by decide : 1048575 < B) (show i < 35 by omega)

theorem whole (v : ℕ) : Has 36 (lab v) (dig (lab v)) := by
  unfold Has
  rw [show 36=35+1 by rfl, Fast.pack_append,
      show pack 1 (fun i => dig (lab v) (35+i)) = dig (lab v) 35 from by simp [pack],dig_cap,
      show pack 35 _ = lab v from small v]
  simp

def sparse (g : ℕ → ℕ) (i : ℕ) := if i%36 = 0 then g (i/36) else 0

theorem diagonal (g : ℕ → ℕ) :
    Has 1260 (Fast.assemble 36 g 35) (sparse g) := by
  unfold Has
  symm
  apply Fast.assemble_eq
  intro i hi
  rw [show 36 = 35+1 by rfl,pack]
  have zero : pack 35 (fun k => sparse g (36*i+(k+1))) = 0 := by
    have := pack_mono (n:=35) (g:=fun _ => 0)
      (f:=fun k => sparse g (36*i+(k+1))) (by
        intro k hk
        simp only [sparse, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k+1 < 36)]
        simp)
    rw [pack_const,mul_zero] at this
    omega
  rw [zero]
  simp [sparse]

theorem mask (v : ℕ) : mat &&& (rep 35 36 * lab v) =
    Fast.assemble 36 (dig (lab v)) 35 := by
  have a : Has 1260 mat (sparse fun _ => B-1) := by
    rw [mat,rep_mul]; exact diagonal _
  have b := const_blocks 35 36 (lab v) _ (small v)
  have hc : ∀ i < 1260, sparse (fun _ => B-1) i < B := by
    intro i hi; unfold sparse; split <;> simp [B]
  have hd : mat < B^1260 := by
    rw [← show pack 1260 _ = mat from a]
    exact pack_lt hc
  rw [← pack_dig (lt_of_le_of_lt Nat.and_le_left hd),
    ← show pack 1260 _ = _ from diagonal (dig (lab v))]
  suffices h : ∀ i < 1260, dig (mat &&& (rep 35 36 * lab v)) i = sparse (dig (lab v)) i by
    apply Nat.le_antisymm <;> apply pack_mono <;> intro i hi <;> rw [h i hi]
  intro i hi
  rw [dig_and,a.get hc hi,b.get (by
    intro k hk
    have := bound v (show k%35 < 36 by omega)
    unfold B; omega) hi]
  unfold sparse
  split
  next h =>
    have e : i%35=i/36 := by omega
    rw [e, Nat.and_comm]
    have hb := bound v (by omega : i/36 < 36)
    rw [B,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  · simp

theorem head_ok (v : ℕ) : Has 1296 (head (lab v)) (fun k => dig (lab v) (k%36)) :=
  const_blocks 36 36 _ _ (whole v)

theorem tail_ok (v : ℕ) : Has 1296 (tail (lab v)) (fun k => dig (lab v) (k/36)) := by
  suffices h : tail (lab v) = down 36 (dig (lab v)) by rw [h]; exact tall 36 (dig (lab v))
  rw [tail,mask,← Mesh.Still.Slots.assemble_times,down,asm]
  conv_rhs => rw [show 36=35+1 by rfl, Fast.assemble]
  rw [dig_cap]
  simp

end E612.Odd.Adaptive
