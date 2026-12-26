import Odd.PrismInventory

/-! A Lean reference reader. The integer index has the same zero-based
order as the three bit planes. The reader never assigns a Boolean to an
unevaluated pair. The formal statements concern these functions, not the
external serialisation. -/
namespace E612.Odd.Prism
open Progress (rule)

inductive Result where
  | kernel (answer : Bool)
  | external
  | unknown
  deriving DecidableEq, Repr

def lookup (r t : ℕ) : Result := by
  letI : Decidable (rule r t) := by unfold rule; infer_instance
  exact if waiting r t then
    if unknown r t then .unknown else .external
  else .kernel (decide (rule r t))

def offset (t : ℕ) := if t=6 then 0 else if t=7 then 62 else if t=8 then 322 else 463175
def index (r t : ℕ) := offset t+(r-19)

def atIndex (i : ℕ) : ℕ × ℕ :=
  if i < 62 then (19+i,6)
  else if i < 322 then (19+(i-62),7)
  else if i < 463175 then (19+(i-322),8)
  else (19+(i-463175),9)

variable {r t i : ℕ}

theorem index_ok (h : Dilation.waiting r t) :
    index r t < 6906875 ∧ atIndex (index r t) = (r,t) := by
  unfold Dilation.waiting Dilation.stop at h
  unfold atIndex index offset
  split_ifs at * <;> simp only [Prod.mk.injEq] <;> omega

theorem index_complete (hi : i < 6906875) :
    Dilation.waiting (atIndex i).1 (atIndex i).2 ∧
    index (atIndex i).1 (atIndex i).2 = i := by
  unfold Dilation.waiting index atIndex
  split_ifs <;> norm_num [Dilation.stop, offset] <;> omega

theorem missing : lookup r t = .unknown ↔ unknown r t := by
  unfold lookup
  split_ifs <;> simp_all
  exact fun h => ‹¬waiting r t› (nested h)

theorem kernel_answer (hr : 2 ≤ r) (ht : 0 < t) {v : Bool}
    (h : lookup r t = .kernel v) : Claim r (t*(3*r-1)) ↔ v = true := by
  unfold lookup at h
  split_ifs at h
  rename_i done
  injection h with eq
  let _ : Decidable (rule r t) := by unfold rule; infer_instance
  rw [←eq, decide_eq_true_eq, explicit_iff hr ht done]

theorem external_answer (hr : 2 ≤ r) (ht : 0 < t)
    (h : lookup r t = .external) (cert : Evidence r t) : Claim r (t*(3*r-1)) := by
  unfold lookup at h
  split_ifs at h
  rename_i active done
  have hi := (Dilation.waiting_bounds (before active)).2.2.2
  exact (conditional_iff hr ht done fun _ => cert).mpr (Or.inr (Or.inl hi))

end E612.Odd.Prism
