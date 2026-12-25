import Odd.DilateSound
import Odd.HexClaim

/-! A joint reduction for an entire interval of ranks. Round consecutive
prefix sums with the same denominator. The error on a pair is strictly
less than max(u,w), and on a triple it is strictly less than one unit.
The rounded word need not have the original period. -/
namespace E612.Odd.Table.Dilate
open Finset Scalar
variable {r s t n i u w : ℕ} {a : ℕ → ℕ} {T : Table}

def prefixMass (a : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, a i

def proj (r s : ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  s*prefixMass a (i+1)/r - s*prefixMass a i/r

def remd (r s : ℕ) (a : ℕ → ℕ) (i : ℕ) := s*prefixMass a i % r

theorem split_mass (r s : ℕ) (a : ℕ → ℕ) (i : ℕ) :
    r*proj r s a i + remd r s a (i+1) = s*a i + remd r s a i := by
  have eq : prefixMass a (i+1) = prefixMass a i + a i := sum_range_succ _ _
  have h := Nat.mod_add_div (s*prefixMass a i) r
  have h' := Nat.mod_add_div (s*prefixMass a (i+1)) r
  unfold proj remd
  rw [Nat.mul_sub]
  have le := Nat.mul_le_mul_left r
    (Nat.div_le_div_right (show s*prefixMass a i ≤ s*prefixMass a (i+1) by rw [eq,Nat.mul_add]; omega) (c:=r))
  rw [eq,Nat.mul_add] at h' le ⊢
  omega

theorem positive (hr : 0 < r) (lo : r ≤ s) (hi : 0 < a i) : 0 < proj r s a i := by
  have q := split_mass r s a i
  have h : remd r s a (i+1) < r := Nat.mod_lt _ hr
  have := Nat.le_mul_of_pos_right s hi
  by_contra! z
  rw [show proj r s a i = 0 by omega, Nat.mul_zero] at q
  omega

theorem project_bound (hr : 0 < r) (s : ℕ) (hy : a i ≤ 2*r*w) :
    proj r s a i ≤ 2*s*w := by
  have h : remd r s a i < r := Nat.mod_lt _ hr
  have hm := Nat.mul_le_mul_left s hy
  rw [show s*(2*r*w)=r*(2*s*w) by ring] at hm
  have q := split_mass r s a i
  by_contra! bad
  have := Nat.mul_le_mul_left r (show 2*s*w+1 ≤ proj r s a i from bad)
  rw [Nat.mul_succ] at this
  omega

theorem project_pair (hr : 0 < r) (s : ℕ) (_hu : 0 < u) (hw : 0 < w)
    (hp : a i*w+a (i+1)*u ≤ 2*r*u*w) :
    proj r s a i*w+proj r s a (i+1)*u < 2*s*u*w + max u w := by
  let A := remd r s a
  have e₀ : A i < r := Nat.mod_lt _ hr
  have e₁ : A (i+1) < r := Nat.mod_lt _ hr
  have err : A i*w+A (i+1)*u < r*max u w + A (i+1)*w + A (i+2)*u := by
    rcases le_total u w with e|e
    · rw [max_eq_right e]
      have := Nat.mul_lt_mul_of_pos_right e₀ hw
      have := Nat.mul_le_mul_left (A (i+1)) e
      omega
    · rw [max_eq_left e]
      have h := Nat.mul_le_mul_right (u-w) e₁.le
      have e₂ := Nat.mul_le_mul_left r e
      rw [Nat.mul_sub, Nat.mul_sub] at h
      have := Nat.mul_lt_mul_of_pos_right e₀ hw
      omega
  have ee := congrArg (· * w) (split_mass r s a i)
  have ef := congrArg (· * u) (split_mass r s a (i+1))
  unfold A at err
  apply Nat.lt_of_mul_lt_mul_left (a:=r)
  linarith only [err,ee,ef,Nat.mul_le_mul_left s hp]

theorem triple (hr : 2 ≤ r) (lo : r ≤ s) (hi : s ≤ 2*r)
    (eq : a i+a (i+1)+a (i+2)=t*(3*r-1)+w) :
    let v := proj r s a i+proj r s a (i+1)+proj r s a (i+2)
    let b := t*(3*s-2)
    b+w+min w t ≤ v ∧ v < b+w+min w t+(w-t+(t-w)+1) := by
  let v := proj r s a i+proj r s a (i+1)+proj r s a (i+2)
  let b := t*(3*s-2)
  have h₀ := split_mass r s a i
  have h₁ := split_mass r s a (i+1)
  have h₂ := split_mass r s a (i+2)
  have l : remd r s a i < r := Nat.mod_lt _ (by omega)
  have h : remd r s a (i+3) < r := Nat.mod_lt _ (by omega)
  have mass : r*v + remd r s a (i+3) + s*t =
      r*(b+2*t) + s*w + remd r s a i := by
    have h₃ : t*(3*r-1)+t=t*(3*r) := by
      rw [← Nat.mul_succ,show (3*r-1).succ=3*r by omega]
    have h₄ : b+2*t=t*(3*s) := by
      unfold b
      rw [Nat.mul_comm 2,← Nat.mul_add,show 3*s-2+2=3*s by omega]
    rw [h₄]
    unfold v
    linarith only [h₀,h₁,h₂,congrArg (s*·) eq,congrArg (s*·) h₃]
  have bb : r*(b+w+min w t) < r*(v+1) ∧ r*v < r*(b+w+min w t+(w-t+(t-w)+1)) := by
    rcases le_total w t with e|e
    · rw [min_eq_left e, Nat.sub_eq_zero_of_le e, zero_add]
      have h₃ : t-w+w=t := Nat.sub_add_cancel e
      constructor <;> linarith only [mass, l,h, Nat.zero_le (remd r s a i),
        Nat.zero_le (remd r s a (i+3)),Nat.mul_le_mul_right (t-w) lo,
        Nat.mul_le_mul_right (t-w) hi,congrArg (s*·) h₃,congrArg (r*·) h₃]
    · rw [min_eq_right e, Nat.sub_eq_zero_of_le e, add_zero]
      have h₃ : w-t+t=w := Nat.sub_add_cancel e
      constructor <;> linarith only [mass, l,h, Nat.zero_le (remd r s a i),
        Nat.zero_le (remd r s a (i+3)),Nat.mul_le_mul_right (w-t) lo,
        Nat.mul_le_mul_right (w-t) hi,congrArg (s*·) h₃,congrArg (r*·) h₃]
  exact ⟨Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left bb.1),Nat.lt_of_mul_lt_mul_left bb.2⟩

private theorem repeated {f : ℕ → ℕ} (h : Function.Periodic f n) (k : ℕ) :
    ∑ i ∈ range (k*n), f i = k*∑ i ∈ range n, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, sum_range_add, Nat.succ_mul, Nat.add_comm (k*_)]
    simp_rw [Nat.add_comm n, h _]
    rw [ih]

private def turn : ℕ → ℕ
  | 0 => 0
  | i+1 => next (turn i)

private theorem turn_lt (i : ℕ) : turn i < 3 := by
  induction i with
  | zero => decide
  | succ i ih => exact next_lt ih

theorem via_table (ok : Checked T)
    (hk : T.k=2*s) (hh : T.h=2*t) (hs : T.R=t*(3*s-2)+2*T.U) (ht' : t ≤ T.U)
    (hr : 2 ≤ r) (ht : 0 < t) (lo : r ≤ s) (hi : s ≤ 2*r) :
    Claim r (t*(3*r-1)) := by
  by_contra neg
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr ht rfl).mp neg
  let u := excess (t*(3*r-1)) n a
  let b := proj r s a
  let P (i : ℕ) := min T.M (T.debt (turn i) (b i) (b (i+1)) (u i))
  have step (i : ℕ) : P i + 2*t ≤ P (i+1) + 2*u (i+1) := by
    have pos (j : ℕ) : 0 < b j := positive (by omega) lo (h.live j)
    obtain ⟨l,l'⟩ := triple hr lo hi (w:=u (i+1)) (h.eq i)
    let v := b i+b (i+1)+b (i+2)
    change t*(3*s-2)+u (i+1)+min (u (i+1)) t ≤ v at l
    change v < t*(3*s-2)+u (i+1)+min (u (i+1)) t+(u (i+1)-t+(t-u (i+1))+1) at l'
    have baseEq : base T = t*(3*s-2) := by unfold base; omega
    have half : T.h/2=t := by omega
    rw [← hh]
    apply transition (w:=u (i+1)) (v:=v) ok (turn_lt i) (h.full (i+1)) (pos i) (pos (i+1))
    · intro hu; omega
    · rw [start,baseEq,half]; exact l
    · rw [start,baseEq,count,half]; exact l'
    · exact Nat.lt_add_of_pos_right (pos (i+2))
    · rfl
    · rw [hk]; exact project_bound (by omega) s ((Hex.relax h).bound i)
    · rw [hk]; exact project_pair (by omega) s (h.full _) (h.full _) (h.pair i)
  have pref (k : ℕ) : k*(2*t) ≤ P k + 2*∑ i ∈ range k, u (i+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, sum_range_succ]; have := step k; omega
  have pu : Function.Periodic u n := h.pu
  have hu : Function.Periodic (fun i => u (i+1)) n := by
    intro i
    change u (i+n+1) = u (i+1)
    rw [show i+n+1=i+1+n by omega, pu (i+1)]
  let k := T.M+1
  have p := pref (k*n)
  rw [repeated hu k, Circuit.shift pu] at p
  have ne : ∑ i ∈ range n, u i < t*n := (Phase.deficit hr rfl h).mp bad
  have cap : P (k*n) ≤ T.M := min_le_left _ _
  have e := Nat.mul_le_mul_left k (Nat.succ_le_of_lt ne)
  rw [Nat.mul_succ] at e
  have e' : k = T.M+1 := rfl
  linarith only [e,p,cap,e']

end E612.Odd.Table.Dilate
