import Remove
/-! Integral transfer on a path. Weights may be multiplied by a common
denominator. The proof requires the pair bounds only. -/
namespace E612.Alternating
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
open scoped Classical
variable {r d : Int} {H L A X D R f g : Seq} {k i n : Nat}

def carry (D R : Seq) : Nat → Int
  | 0 => 0
  | n+1 => max 0 (carry D R n+D n-R n)

theorem tight (D R : Seq) (n : Nat) :
    ∃ i m, i+m=n ∧ carry D R n - R n = gain D R i m := by
  induction n with
  | zero => exact ⟨0,0,rfl,by simp [carry,gain]⟩
  | succ n ih =>
    by_cases h : carry D R n + D n ≤ R n
    · exact ⟨n+1,0,rfl,by rw [carry,gain]; omega⟩
    obtain ⟨i,m,eq,v⟩ := ih
    refine ⟨i,m+1,by omega,?_⟩
    rw [carry,back,eq]
    omega

theorem covered (u : Chain r d H L A X k) (len : n≤k) :
    carry (demand H L) (room k H L) n ≤ room k H L n := by
  obtain ⟨i,m,h,e⟩ := tight (demand H L) (room k H L) n
  have := cuts u (i:=i) (n:=m) (by omega)
  omega

def wt (D g : Seq) (j : Nat) := D j*g j

theorem oneStep {p q s a b c : Int} (pa : p≤a) (qr : p+q-a≤s)
    (pos : 0≤s) (inflow : b≤c) (outflow : b≤r) (pb : 0≤b) :
    p*c + q*b - a*c ≤ s*r := by
  have := Int.mul_nonneg (show 0≤a-p by omega) (show 0≤c-b by omega)
  have := Int.mul_nonneg (show 0≤s-(p+q-a) by omega) pb
  have := Int.mul_nonneg pos (show 0≤r-b by omega)
  grind

theorem flow (cap : ∀ j, j≤k → carry D R j ≤ R j)
    (lo : ∀ j, j≤k → 0≤f j)
    (hi : ∀ j, j<k → 0≤g j ∧ g j≤f j ∧ g j≤f (j+1))
    (len : i+n≤k) :
    carry D R i * f i + gain (wt D g) (wt R f) i n ≤ 0 := by
  induction n generalizing i with
  | zero =>
    rw [gain]
    have := Int.mul_nonneg (show 0≤R i-carry D R i by have := cap i len; omega) (lo i len)
    unfold wt
    grind
  | succ n ih =>
    have t := ih (i:=i+1) (by omega)
    obtain ⟨h,p,q⟩ := hi i (by omega)
    have m := oneStep (q:=D i) (s:=carry D R (i+1)) (cap i (by omega))
      (by rw [carry]; omega) (by rw [carry]; omega) p q h
    rw [gain]
    unfold wt at t ⊢
    omega

noncomputable def bonus (H L g f : Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => (if peak H L i then H i*g i-L i*f i-L (i+1)*f (i+1) else 0) +
      bonus H L g f (i+1) n

noncomputable def prev (H L f : Seq) (i : Nat) :=
  if 0<i ∧ peak H L (i-1) then L i*f i else 0

theorem exactLoss (u : Chain r d H L A X k) (g f : Seq) (len : i+n=k) :
    gain (wt H g) (wt L f) i n =
      gain (wt (demand H L) g) (wt (room k H L) f) i n +
        bonus H L g f i n - prev H L f i := by
  induction n generalizing i with
  | zero =>
    rw [gain,gain,bonus]
    unfold wt room taken prev
    have : ¬i<k := by omega
    simp [this]
    split <;> omega
  | succ n ih =>
    rw [gain,gain,bonus,ih (i:=i+1) (by omega)]
    have t : i<k := by omega
    have v : peak H L i → ¬(0<i ∧ peak H L (i-1)) := by
      rintro q ⟨a,b⟩
      have x := apart u (i:=i-1) (by omega) b
      rw [show i-1+1=i by omega] at x
      exact x q
    unfold wt room taken prev demand
    simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, true_and, t]
    by_cases q : peak H L i
    · simp [q,v q]; omega
    simp [q]
    split <;> omega

theorem signed (u : Chain r d H L A X k)
    (lo : ∀ j, j≤k → 0≤f j)
    (hi : ∀ j, j<k → 0≤g j ∧ g j≤f j ∧ g j≤f (j+1)) :
    gain (wt H g) (wt L f) 0 k ≤ bonus H L g f 0 k := by
  have h := flow (fun _ len => covered u len) lo hi (i:=0) (n:=k) (by omega)
  rw [exactLoss u g f (by omega)]
  rw [carry,Int.zero_mul] at h
  have p : prev H L f 0=0 := by simp [prev]
  omega
end E612.Alternating
