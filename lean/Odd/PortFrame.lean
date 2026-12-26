import Odd.PortDual

/-! A window of five widths can be completed by just one additional layer.
The exterior excesses may increase. This can only decrease the demands
at the two ends of the specified three-cap transition. -/
namespace E612.Odd.Port
open Scalar
open Mark (count due)
set_option maxHeartbeats 2400000
variable {r d x y z p q w n k : ℕ} {a u : ℕ → ℕ}

def Frame (r d x y z p q w : ℕ) :=
  let l := d+p-(x+y)
  let h := d+w-(y+z)
  0<x ∧ x≤2*d ∧ 0<y ∧ y≤2*d ∧ 0<z ∧ z≤2*d ∧
  0<p ∧ 0<q ∧ 0<w ∧ x+y+z=d+q ∧ 0<l ∧ l≤2*d ∧ 0<h ∧ h≤2*d ∧
  contact (2*r) l x y (d+l+x) p q ∧ contact (2*r) x y z p q w ∧
  contact (2*r) y z h q w (d+h+z)

def Occurs (r d x y z p q w : ℕ) :=
  ∃ a u, Word (2*r) d 6 a u ∧ (∀ i, a i ≤ 2*d) ∧
    a 1=x ∧ a 2=y ∧ a 3=z ∧ u 1=p ∧ u 2=q ∧ u 3=w

theorem easier {P W : ℕ} (e : contact k x y z p q w) (l : p ≤ P) (h : w ≤ W) :
    contact k x y z P q W := by
  refine ⟨e.1,?_⟩
  apply le_trans _ e.2
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.sub_le_sub_left
    (Nat.mul_le_mul_left _ l) _) _) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _)

theorem frame (h : Word (2*r) d n a u) (bd : ∀ i, a i ≤ 2*d) (i : ℕ) :
    Frame r d (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) := by
  have pn := h.pos
  have l := h.contacts (i+(n-1))
  have el := h.eq (i+(n-1))
  have ell := h.eq (i+(n-1)+(n-1))
  rw [show i+(n-1)+1=i+n by omega,show i+(n-1)+2=i+1+n by omega,
    h.pa _,h.pa _,h.pu _] at el
  rw [show i+(n-1)+1=i+n by omega,show i+(n-1)+2=i+1+n by omega,
    h.pa _,h.pa _,h.pu _,h.pu _] at l
  rw [show i+(n-1)+(n-1)+1=i+(n-1)+n by omega,show i+(n-1)+(n-1)+2=i+n+n by omega,
    h.pa _,h.pa _,h.pa _,h.pu _] at ell
  have eh := h.eq (i+1)
  have ehh := h.eq (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at eh ehh
  have ll := bd (i+(n-1)+(n-1))
  have hh := bd (i+4)
  unfold Frame
  dsimp only
  rw [show d+u i-(a i+a (i+1))=a (i+(n-1)) by omega,
      show d+u (i+2)-(a (i+1)+a (i+2))=a (i+3) by omega]
  exact ⟨h.live _,bd _,h.live _,bd _,h.live _,bd _,h.full _,h.full _,h.full _,h.eq i,
    h.live _,bd _,h.live _,bd _,easier l (by omega) le_rfl,h.contacts i,
    easier (h.contacts (i+1)) le_rfl (by simp only [Nat.add_assoc,Nat.reduceAdd];omega)⟩

theorem outer {P : ℕ} (hr : 2 ≤ r) (hd : 0 < d) (hy : 0 < y) :
    contact (2*r) (2*d) y x (d+P+y) (d+y+x) p := by
  have e : (y-1)/(d+y+x)=0 := Nat.div_eq_of_lt (by omega)
  have l := Nat.mul_le_mul_right (d+P+y) (show 2 ≤ 2*r-1 by omega)
  simp only [contact,e,zero_add,one_mul]
  omega

theorem mirror (h : contact k x y z p q w) : contact k z y x w q p := by
  exact ⟨h.1,by rw [Nat.add_right_comm]; exact h.2⟩

theorem block (hr : 2 ≤ r) (hd : 0 < d) :
    contact (2*r) z (2*d) x (d+z+w) (d+x+z) (d+x+p) := by
  have m : (2*d-1)/(d+x+z) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  let b := 2*r-((2*d-1)/(d+x+z)+1)
  have a := Nat.mul_le_mul_right (d+z+w) (by unfold b;omega : 1 ≤ b)
  have c := Nat.mul_le_mul_right (d+x+p) (by unfold b;omega : 1 ≤ b)
  have f := (Nat.div_lt_iff_lt_mul (by omega : 0<d+x+z)).mp
    (Nat.lt_succ_self ((2*d-1)/(d+x+z)))
  rw [Nat.succ_eq_add_one] at f
  simp only [one_mul] at a c
  unfold b at a c
  unfold contact
  dsimp only
  omega

def six (a b c d e f i : ℕ) : ℕ :=
  match i%6 with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

theorem six_per (a b c d e f : ℕ) : Function.Periodic (six a b c d e f) 6 := by
  intro i;unfold six;rw [Nat.add_mod_right]

theorem realize (hr : 2 ≤ r) (f : Frame r d x y z p q w) : Occurs r d x y z p q w := by
  let l := d+p-(x+y)
  let h := d+w-(y+z)
  let a := six l x y z h (2*d)
  let u := six (d+l+x) p q w (d+h+z) (d+l+h)
  have pa := six_per l x y z h (2*d)
  have pu := six_per (d+l+x) p q w (d+h+z) (d+l+h)
  change Function.Periodic a 6 at pa
  change Function.Periodic u 6 at pu
  obtain ⟨hx,bx,hy,by',hz,bz,hp,hq,hw,eq,hl,bl,hh,bh,c₁,c₂,c₃⟩ := f
  have hd : 0 < d := by omega
  have el : l+x+y=d+p := by unfold l;omega
  have eh : y+z+h=d+w := by unfold h;omega
  have all (i : ℕ) : 0<a i ∧ a i ≤ 2*d ∧ 0<u i ∧
      a i+a (i+1)+a (i+2) = d+u (i+1) ∧
      contact (2*r) (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) := by
    suffices ∀ j < 6, 0<a j ∧ a j ≤ 2*d ∧ 0<u j ∧
        a j+a (j+1)+a (j+2) = d+u (j+1) ∧
        contact (2*r) (a j) (a (j+1)) (a (j+2)) (u j) (u (j+1)) (u (j+2)) by
      have g := this (i%6) (Nat.mod_lt _ (by decide))
      have qa (j : ℕ) : a (i%6+j) = a (i+j) := by
        rw [← periodic_mod pa (i%6+j),Nat.mod_add_mod,periodic_mod pa]
      have qu (j : ℕ) : u (i%6+j) = u (i+j) := by
        rw [← periodic_mod pu (i%6+j),Nat.mod_add_mod,periodic_mod pu]
      rwa [periodic_mod pa,periodic_mod pu,qa,qa,qu,qu] at g
    intro j bj
    change 0<l at hl
    change 0<h at hh
    change l≤2*d at bl
    change h≤2*d at bh
    interval_cases j <;> simp only [a,u,six,Nat.reduceMod,Nat.reduceAdd] <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> try omega
    · exact mirror (outer hr hd hh)
    · exact block hr hd
    · rw [Nat.add_right_comm d l h]
      exact outer hr hd hl
  exact ⟨a,u,⟨by decide,pa,pu,fun i => (all i).1,fun i => (all i).2.2.1,
     fun i => (all i).2.2.2.1,fun i => contact_pivot (all i).2.2.2.2⟩,
     fun i => (all i).2.1,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem frame_iff (hr : 2 ≤ r) : Frame r d x y z p q w ↔ Occurs r d x y z p q w := by
  refine ⟨realize hr,?_⟩
  rintro ⟨a,u,h,bd,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact frame h bd 1
end E612.Odd.Port
