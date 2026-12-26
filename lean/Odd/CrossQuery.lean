import OddRim
import Odd.CrossNineSurface

/-! The v17 reader preserves all unconditional answers and splits the
external cases by the exact type of certificate still required. -/
namespace E612.Odd.Cross
open Finset
set_option maxRecDepth 8192
variable {r t : ℕ}

inductive Result where
  | kernel (answer : Bool)
  | c11
  | surface
  | unknown
  deriving DecidableEq, Repr

def lookup (r t : ℕ) :=
  match Rim.lookup r t with
  | .kernel b => Result.kernel b
  | .external => Result.c11
  | .unknown => if t=8 ∨ 3000 ≤ r then Result.surface else Result.unknown

def unknown (r t : ℕ) := t=9 ∧ 193 ≤ r ∧ r<3000

theorem missing : lookup r t = .unknown ↔ unknown r t := by
  have eq : lookup r t = .unknown ↔ Rim.lookup r t = .unknown ∧ ¬(t=8 ∨ 3000 ≤ r) := by
    unfold lookup
    cases Rim.lookup r t <;> simp
  rw [eq,Rim.missing]
  unfold unknown Rim.unknown Rim.cut Rim.boundary
  split_ifs <;> omega

theorem surface_iff : lookup r t = .surface ↔
    (t=8 ∧ 193 ≤ r ∧ r<11433) ∨ (t=9 ∧ 3000 ≤ r ∧ r<99981) := by
  have eq : lookup r t = .surface ↔ Rim.lookup r t = .unknown ∧ (t=8 ∨ 3000 ≤ r) := by
    unfold lookup
    cases Rim.lookup r t <;> simp
    tauto
  rw [eq,Rim.missing]
  unfold Rim.unknown Rim.cut Rim.boundary
  split_ifs <;> omega

theorem kernel_answer (hr : 2 ≤ r) (ht : 0 < t) {v : Bool}
    (h : lookup r t = .kernel v) : Claim r (t*(3*r-1)) ↔ v = true := by
  apply Rim.kernel_answer hr ht
  unfold lookup at h
  cases eq : Rim.lookup r t <;> simp [eq] at h ⊢
  · exact h
  split at h <;> contradiction

theorem c11_answer (hr : 2 ≤ r) (ht : 0 < t) (h : lookup r t = .c11)
    (cert : Rim.Evidence r t) : Claim r (t*(3*r-1)) := by
  apply Rim.external_answer hr ht _ cert
  unfold lookup at h
  cases eq : Rim.lookup r t <;> simp [eq] at h ⊢
  split at h <;> contradiction

theorem surface_answer (h : lookup r t = .surface) {P : ℚ → ℚ → ℚ}
    (cert : if t=8 then Surface P else Nine.Surface P) : Claim r (t*(3*r-1)) := by
  rcases surface_iff.mp h with ⟨rfl,hr,_⟩|⟨rfl,hr,_⟩
  · exact eight cert hr rfl
  · exact Nine.nine cert hr rfl

theorem unknown_count : {p : ℕ × ℕ | lookup p.1 p.2 = .unknown}.ncard = 2807 := by
  have eq : {p : ℕ × ℕ | lookup p.1 p.2 = .unknown} =
      (↑(Ico 193 3000 ×ˢ ({9} : Finset ℕ)) : Set (ℕ × ℕ)) := by
    ext x; simp only [Set.mem_ofPred,missing,unknown,Finset.mem_coe,Finset.mem_product,Finset.mem_Ico,Finset.mem_singleton];tauto
  rw [eq,Set.ncard_coe_finset,card_product,card_singleton,mul_one,Nat.card_Ico]

theorem surface_count : {p : ℕ × ℕ | lookup p.1 p.2 = .surface}.ncard = 108221 := by
  have sub : {p : ℕ × ℕ | lookup p.1 p.2 = .unknown} ⊆ {p : ℕ × ℕ | Rim.unknown p.1 p.2} := by
    rintro ⟨x,y⟩ h
    obtain ⟨rfl,l,u⟩ := missing.mp h
    exact ⟨l,by change _ < 99981;omega⟩
  have fin : {p : ℕ × ℕ | Rim.unknown p.1 p.2}.Finite :=
    Dilation.finite_pending.subset fun _ h => Dilation.mem_pending.mpr (Rim.before (Rim.nested h))
  have hc := Set.ncard_sdiff_add_ncard_of_subset sub fin
  have eq : {p : ℕ × ℕ | Rim.unknown p.1 p.2} \ {p : ℕ × ℕ | lookup p.1 p.2 = .unknown} =
      {p : ℕ × ℕ | lookup p.1 p.2 = .surface} := by
    ext p
    simp only [Set.mem_sdiff,Set.mem_ofPred,missing,surface_iff,unknown,
      Rim.unknown,Rim.cut,Rim.boundary]
    split_ifs <;> omega
  rw [eq,unknown_count,Rim.unknown_count] at hc
  exact Nat.add_right_cancel hc

theorem external_count :
    {p : ℕ × ℕ | lookup p.1 p.2 = .c11 ∨ lookup p.1 p.2 = .surface}.ncard = 108863 := by
  have sub : {p : ℕ × ℕ | lookup p.1 p.2 = .unknown} ⊆ {p : ℕ × ℕ | Rim.waiting p.1 p.2} := by
    rintro ⟨x,y⟩ h
    obtain ⟨rfl,l,u⟩ := missing.mp h
    apply Rim.nested
    exact ⟨l,by change _ < 99981;omega⟩
  have fin : {p : ℕ × ℕ | Rim.waiting p.1 p.2}.Finite :=
    Dilation.finite_pending.subset fun _ h => Dilation.mem_pending.mpr (Rim.before h)
  have hc := Set.ncard_sdiff_add_ncard_of_subset sub fin
  have eq : {p : ℕ × ℕ | Rim.waiting p.1 p.2} \ {p : ℕ × ℕ | lookup p.1 p.2 = .unknown} =
      {p : ℕ × ℕ | lookup p.1 p.2 = .c11 ∨ lookup p.1 p.2 = .surface} := by
    ext p
    simp only [Set.mem_sdiff,Set.mem_ofPred,lookup,Rim.lookup]
    split_ifs <;> simp_all
  rw [eq,unknown_count,Rim.kernel_remaining] at hc
  exact Nat.add_right_cancel hc
end E612.Odd.Cross
