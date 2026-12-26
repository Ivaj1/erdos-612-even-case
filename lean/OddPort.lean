import OddRim
import Odd.PortInterval
import Odd.PortPassage

/-! No change in evidence levels. The new criteria include all ranks
remaining in Rim.unknown, with no change of the graph predicate. -/
namespace E612.Odd.Port
variable {r d t : ℕ}

theorem band (h : Rim.unknown r t) (hd : d=t*(3*r-1)) : Band r t d := by
  unfold Rim.unknown Rim.cut Rim.boundary at h
  have ht : t=8 ∨ t=9 := by split_ifs at h <;> omega
  rcases ht with rfl|rfl <;> exact ⟨by decide,by omega,by omega,hd⟩

theorem limit (b : Band r t d) : Mark.limit r d = 3*t := by
  have e := b.balance
  have l := b.large
  have z := b.pos
  have eq : 3*t*r = 3*r*t := by ring
  have eq' : (3*t+1)*r = 3*r*t+r := by ring
  unfold Mark.limit
  have pos : 0<r-1 := by omega
  apply le_antisymm
  · have high : (d-1)/(r-1)<3*t+1 := by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_sub,Nat.mul_one]
      omega
    omega
  rw [Nat.le_div_iff_mul_le pos,Nat.mul_sub,Nat.mul_one]
  omega

theorem compression (h : Rim.unknown r t) (hd : d=t*(3*r-1)) :
    13*states d t < Mark.states d (Mark.limit r d) := by
  rw [limit (band h hd)]
  unfold Rim.unknown Rim.cut Rim.boundary at h
  have ht : t=8 ∨ t=9 := by split_ifs at h <;> omega
  unfold states Mark.states
  rw [Nat.mul_left_comm 13]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  rcases ht with rfl|rfl <;> decide

theorem original (h : Rim.unknown r t) (hd : d=t*(3*r-1)) :
    (∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      (G.diam : ℝ) ≤ (3*(r:ℝ)-1)/r * (Fintype.card V / d) + C) ↔
      ∃ A : Node d t → ℤ, Prices r A :=
  dual (band h hd)

theorem exact_local (h : Rim.unknown r t) (hd : d=t*(3*r-1)) {H : ℕ} (ub : r ≤ H) :
    Claim r d ↔ ∃ P, Good H r t P :=
  price_iff (band h hd) ub

theorem asymptotic (h : Rim.unknown r t) (hd : d=t*(3*r-1)) :
    Eventual r d ↔ evaluate r t d = true := by
  have b := band h hd
  rw [evaluate_iff b,eventual_iff b.rank]

/-- Even allowing an arbitrary origin and period, one rank cannot give
all the indicated centred letters from the interior of a mixed path. -/
def Match (r t : ℕ) (l : List Step) :=
  ∃ (n j : ℕ) (a u : ℕ → ℕ), Scalar.Word (2*r) (t*(3*r-1)) n a u ∧
   ∀ i s x p, l[i]? = some (s,x,p) →
     a (j+i)+249*t = r*t+x ∧ u (j+i) = p

theorem must_pay {l : List Step} (h : Match r t l)
    {i s x p s' y q : ℕ} (e : l[i]? = some (s,x,p)) (f : l[i+1]? = some (s',y,q)) :
    (r*t+x)*q+(r*t+y)*p ≤ 2*r*p*q+249*t*q+249*t*p := by
  obtain ⟨_,j,a,u,w,h⟩ := h
  obtain ⟨g,g'⟩ := h _ _ _ _ e
  obtain ⟨k,k'⟩ := h _ _ _ _ f
  rw [← Nat.add_assoc] at k k'
  have v := w.pair (j+i)
  rw [g',k'] at v
  rw [← g,← k,Nat.add_mul,Nat.add_mul]
  omega

theorem fixed8 (r : ℕ) : ¬ Match r 8 path8 := by
  intro h
  have a := must_pay (i:=361) (x:=1656) (p:=10) (y:=4316) (q:=13) (s:=249) (s':=249)
    h (by decide +kernel) (by decide +kernel)
  have b := must_pay (i:=647) (x:=5021) (p:=13) (y:=474) (q:=1) (s:=193) (s':=193)
    h (by decide +kernel) (by decide +kernel)
  omega

theorem fixed9 (r : ℕ) : ¬ Match r 9 path9 := by
  intro h
  have a := must_pay (i:=289) (x:=2094) (p:=14) (y:=4521) (q:=13) (s:=237) (s':=249)
    h (by decide +kernel) (by decide +kernel)
  have b := must_pay (i:=635) (x:=5639) (p:=15) (y:=538) (q:=1) (s:=193) (s':=193)
    h (by decide +kernel) (by decide +kernel)
  omega
end E612.Odd.Port
