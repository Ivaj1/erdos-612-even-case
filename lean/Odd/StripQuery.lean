import OddCross
import Odd.StripIntervals
import Odd.StripSurface
/-! Inventory of the external hypotheses in the explicit rule. -/
namespace E612.Odd.Cross.Strip
open Progress (rule)
variable {r t : ℕ}

inductive Source where
  | kernel (answer : Bool)
  | c11
  | oldSurface
  | block
  | strip
  deriving DecidableEq, Repr

def lookup (r t : ℕ) :=
  match Cross.lookup r t with
  | .kernel v => Source.kernel v
  | .c11 => .c11
  | .surface => .oldSurface
  | .unknown => if r<1600 then .block else .strip

theorem block_iff : lookup r t = .block ↔ t=9 ∧ 193 ≤ r ∧ r<1600 := by
  have eq : lookup r t = .block ↔ Cross.lookup r t = .unknown ∧ r<1600 := by
    unfold lookup
    cases Cross.lookup r t <;> simp
  rw [eq,Cross.missing]
  unfold Cross.unknown;omega

theorem strip_iff : lookup r t = .strip ↔ t=9 ∧ 1600 ≤ r ∧ r<3000 := by
  have eq : lookup r t = .strip ↔ Cross.lookup r t = .unknown ∧ 1600 ≤ r := by
    unfold lookup
    cases Cross.lookup r t <;> simp
  rw [eq,Cross.missing]
  unfold Cross.unknown;omega

theorem kernel_iff {v : Bool} : lookup r t = .kernel v ↔ Cross.lookup r t = .kernel v := by
  unfold lookup
  cases Cross.lookup r t <;> simp
  split <;> simp

theorem kernel_answer (hr : 2≤r) (ht : 0<t) {v : Bool} (k : lookup r t = .kernel v) :
    Claim r (t*(3*r-1)) ↔ v=true := Cross.kernel_answer hr ht (kernel_iff.mp k)

theorem external_iff : (¬∃ v, lookup r t = .kernel v) ↔ Rim.waiting r t := by
  simp only [kernel_iff]
  unfold Cross.lookup Rim.lookup
  split_ifs <;> simp_all

theorem external_count :
    {p : ℕ × ℕ | ¬∃ v, lookup p.1 p.2 = .kernel v}.ncard = 111670 := by
  simp only [external_iff]
  exact Rim.kernel_remaining

/-- All four kinds of finite data. The definitions contain the concrete
conditions. No inhabitant of this structure is assumed globally. -/
structure Certificates : Prop where
  individual : ∀ {r t}, Cross.lookup r t = .c11 → Rim.Evidence r t
  eight : ∃ P, Cross.Surface P
  nine : ∃ P, Cross.Nine.Surface P
  middle : ∃ P, Surface P
  blocks : ∀ v ∈ intervals, ∃ G, Block v.1 v.2 G

theorem explicit_iff (hr : 2≤r) (ht : 0<t) (c : Certificates) :
    Claim r (t*(3*r-1)) ↔ rule r t := by
  refine ⟨Progress.necessary_rule hr ht,fun yes => ?_⟩
  cases e : Cross.lookup r t with
  | kernel v =>
    have h : ¬Rim.waiting r t := fun k =>
      (external_iff.mpr k) ⟨v,kernel_iff.mpr e⟩
    exact (Rim.explicit_iff hr ht h).mpr yes
  | c11 => exact Cross.c11_answer hr ht e (c.individual e)
  | surface =>
    rcases Cross.surface_iff.mp e with ⟨rfl,l,_⟩ | ⟨rfl,l,_⟩
    · obtain ⟨_,s⟩ := c.eight
      exact Cross.eight s l rfl
    obtain ⟨_,s⟩ := c.nine
    exact Cross.Nine.nine s l rfl
  | unknown =>
    obtain ⟨rfl,l,_⟩ := Cross.missing.mp e
    by_cases sm : r<1600
    · obtain ⟨v,mem,ha,hb,hc⟩ := covered l sm
      obtain ⟨_,s⟩ := c.blocks v mem
      exact s.claim ha hb hc rfl
    obtain ⟨_,s⟩ := c.middle
    exact nine s (by omega) rfl

end E612.Odd.Cross.Strip
