import Odd.Threshold

/-! Two cheap sufficient arithmetic checks. Their failure says nothing
about the graph inequality. The exact general criterion remains available. -/
namespace E612.Odd
open E612.Odd.Uniform Arc

def closing (r t : ℕ) : Prop :=
  let d := t*(3*r-1)
  let τ := 2*r-1
  let b := d/τ
  let a := d - ((τ-1)*d)/τ
  let s := t+τ
  let g := (a+b-s)/(b+1-s)
  1 ≤ g ∧ g+2 ≤ 2*r ∧ s ≤ b ∧ a ≤ g*(b+1-s) ∧ d-s ≤ (2*r-g)*(a+b-s)

instance (r t : ℕ) : Decidable (closing r t) := by unfold closing; infer_instance

theorem closing_false {r t : ℕ} (hr : 4 ≤ r) (ht : 0 < t) (hc : closing r t) :
    ¬Claim r (t*(3*r-1)) :=
  where_valid hr ht ⟨hc.1,hc.2.1⟩ hc.2.2

def testTriple (r t n a h m : ℕ) : Prop :=
  let d := t*(3*r-1)
  0 < n ∧ 0 < a ∧ 0 < h ∧ 0 < m ∧ 6*n ≤ 2*r ∧
  d+2*a ≤ z a n + (2*r-3*n)*(8*a) ∧ 2*z a n+h < d ∧ h+1 ≤ z a n ∧
  d ≤ (2*r-2)*(h+1) ∧ z a n+m*h < d ∧ d ≤ 2*z a n + m*h ∧
  n*(8*a)+m*(h+1)+1 < (n+m)*t+r*t

instance (r t n a h m : ℕ) : Decidable (testTriple r t n a h m) := by
  unfold testTriple; infer_instance

theorem testTriple_false {r t n a h m : ℕ} (hr : 2 ≤ r) (ht : 0 < t)
    (hc : testTriple r t n a h m) : ¬Claim r (t*(3*r-1)) := by
  obtain ⟨hn,ha,hh,hm,width,bulk,long,high,slope,end1,end2,gap⟩ := hc
  exact Uniform.negative hr ht ⟨⟨hn,ha,hh,hm⟩,width,bulk,long,high,slope,end1,end2⟩ gap

def twoSlopes (r t : ℕ) : Prop :=
  let d := t*(3*r-1)
  let a := (t+4)/5
  let h := d/(2*r-2)
  let n := (2*r*8*a-d-2*a)/(18*a)
  let m := cd (d-2*z a n) h
  testTriple r t n a h m

instance (r t : ℕ) : Decidable (twoSlopes r t) := by unfold twoSlopes; infer_instance

theorem slopes_false {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (hc : twoSlopes r t) :
    ¬Claim r (t*(3*r-1)) := by
  unfold twoSlopes at hc
  exact testTriple_false hr ht hc


/-- For each t ≥ 201 the lower bound on r here is finite. -/
def longEnough (r t : ℕ) : Prop :=
  180 ≤ r ∧ 200 ≤ t ∧ 5*t+120*(r/18)+110 < 3*(r/18)*t/5

instance (r t : ℕ) : Decidable (longEnough r t) := by unfold longEnough; infer_instance

theorem eventual (r t : ℕ) (hr : 33480 ≤ r) (ht : 201 ≤ t) :
    ¬Claim r (t*(3*r-1)) := by
  apply Uniform.tail (by omega) (by omega)
  have hp := Nat.mul_le_mul_left (r/18-1860) ht
  have he := congrArg (fun x => x*t) (Nat.sub_add_cancel (show 1860 ≤ r/18 by omega))
  rw [Nat.mul_comm _ 201] at hp
  rw [Nat.add_mul] at he
  rw [Nat.mul_assoc]
  omega
end E612.Odd
