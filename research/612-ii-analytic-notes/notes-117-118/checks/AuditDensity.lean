import CanopyDensity
/- Auditing the counting convention and the signs in notes CXVII and CXVIII. -/
namespace E612.WindowAudit
open HalfCore Ivy Canopy
variable {n : Nat} {r D : Int} {a u : HalfCore.Seq}

def emptyAt (D : Int) (a : HalfCore.Seq) (i : Nat) : Bool :=
  decide (D < a i ∧ D < a (i+1) ∧ D < a (i+2) ∧ D < a (i+3))

def count (D : Int) (a : HalfCore.Seq) (n : Nat) : Int :=
  ((List.range n).filter (emptyAt D a)).length

theorem countEq (r : Int) (a : HalfCore.Seq) (n : Nat) :
    count (r-6) a n = total (blank r a) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [HalfCore.join (blank r a) 0 n 1, ← ih]
    unfold count
    simp only [List.range_succ, List.filter_append, List.length_append, total, Nat.zero_add,
      Int.natCast_add, Int.add_zero]
    by_cases h : r-6 < a n ∧ r-6 < a (n+1) ∧ r-6 < a (n+2) ∧ r-6 < a (n+3)
    · simp [emptyAt, blank, h, GT.gt]
    · simp [emptyAt, blank, h, GT.gt]

theorem allFour (h : per n a) (hn : 0 < n)
    (v : ∀ i, i < n → emptyAt D a i = false) : frequent a D := by
  intro i
  have p (j : Nat) : a (i%n+j) = a (i+j) := by
    have k := periodMul h (i%n+j) (i/n)
    rw [show i%n+j+n*(i/n)=i+j by rw [Nat.add_right_comm,Nat.mod_add_div]] at k
    exact k.symm
  have f := v (i%n) (Nat.mod_lt i hn)
  have g : a (i%n) = a i := by simpa using p 0
  unfold emptyAt at f
  rw [g,p,p,p] at f
  simp only [decide_eq_false_iff_not] at f
  omega

theorem nine (hr : 16 ≤ r) (h : Input r 9 n a u) :
    (n:Int) ≤ 360*(total a 0 n-9*r*n) + 7200*count (r-6) a n := by
  rw [countEq]
  exact density hr h

theorem unmarkedDebt (hr : 16 ≤ r) (h : Input r 9 n a u)
    (bad : total a 0 n < 9*r*n) :
    (n:Int)+360*(9*r*n-total a 0 n) ≤ 7200*count (r-6) a n ∧
    (n:Int) < 7200*count (r-6) a n := by
  have := nine hr h
  omega

theorem ceiling (hr : 16 ≤ r) (h : Input r 9 n a u)
    (v : count (r-6) a n = 0) :
    ((n:Int)+359)/360 ≤ total a 0 n-9*r*n ∧ 9*r*n < total a 0 n := by
  have := nine hr h
  have := h.len
  omega

theorem threshold (hr : 16 ≤ r) (h : Input r 9 n a u)
    (v : 7200*count (r-6) a n ≤ (n:Int)) : 9*r*n ≤ total a 0 n := by
  have := nine hr h
  omega

theorem twelve (h : Input 12 10 n a u) (bad : total a 0 n < 120*n) :
    ∃ i, i < n ∧ 6 ≤ a i ∧ 6 ≤ a (i+1) ∧ 6 ≤ a (i+2) ∧ 6 ≤ a (i+3) := by
  by_cases e : ∃ i, i < n ∧ 6 ≤ a i ∧ 6 ≤ a (i+1) ∧ 6 ≤ a (i+2) ∧ 6 ≤ a (i+3)
  · exact e
  have q : ∀ i, i < n → emptyAt 5 a i = false := by
    intro i hi
    simp only [emptyAt, decide_eq_false_iff_not]
    intro f
    exact e ⟨i,hi,by omega⟩
  exact False.elim ((Int.not_le.mpr bad) (twelveFour h (allFour h.width h.len q)))

theorem cliffSigns (k : Int) (hk : 5 ≤ k) (hr : r = 26*k) :
    115*r+121*k+39 ≤ 120*r ∧
    weight r*(-4*k-8)+40*(24*r+10-22*k) < weight r*(-4*k+10) ∧
    weight r*(-4*k+10) < 0 ∧ 0 < 196*r-76-16*k := by
  have h := Int.mul_neg_of_pos_of_neg (show 0 < weight r by unfold weight; omega)
    (show -4*k+10 < 0 by omega)
  unfold weight at *
  constructor
  · omega
  constructor
  · grind
  exact ⟨h,by omega⟩

/- A negative distance-four bill in the wider nine-band D = r-1.
   The whole word has positive width surplus. -/
set_option maxHeartbeats 2000000

def sample (i : Nat) : Int :=
  ([1602,1602,733,29,40,736,40,29,733,1602,1602] : List Int).getD (i%11) 0
def excess (i : Nat) : Int :=
  ([4005,3136,1563,1,4,15,4,1,1563,3136,4005] : List Int).getD (i%11) 0
def slots (i : Nat) : Int := (sample i-1)/excess i+1
def word (i : Nat) : Large.Pt := ⟨sample i,excess i,slots i⟩

theorem sampleInput : Input 30 9 11 sample excess := by
  have localCheck (j : Nat) :
      1 ≤ sample j ∧ sample j ≤ 1602 ∧ 1 ≤ excess j ∧
      sample j+sample (j+1)+sample (j+2) = 801+excess (j+1) ∧
      Contact 30 (sample j) (sample (j+1)) (sample (j+2))
        (excess j) (excess (j+1)) (excess (j+2)) (slots (j+1)) := by
    have fin : ∀ x : Fin 11,
      1 ≤ sample x.val ∧ sample x.val ≤ 1602 ∧ 1 ≤ excess x.val ∧
      sample x.val+sample (x.val+1)+sample (x.val+2) = 801+excess (x.val+1) ∧
      Contact 30 (sample x.val) (sample (x.val+1)) (sample (x.val+2))
        (excess x.val) (excess (x.val+1)) (excess (x.val+2)) (slots (x.val+1)) := by
        unfold Contact
        decide +kernel
    have h := fin ⟨j%11, Nat.mod_lt _ (by decide)⟩
    simpa only [slots, sample, excess, Nat.mod_mod, Nat.mod_add_mod] using h
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [sample]
  · intro i
    simp [excess]
  · intro i
    exact ⟨(localCheck i).1, (localCheck i).2.1⟩
  · intro i
    exact (localCheck i).2.2.1
  · intro i
    exact (localCheck i).2.2.2.1
  · intro i
    exact ⟨_, (localCheck i).2.2.2.2⟩

theorem sampleGap : Ivy.long word 29 3 7 := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · unfold Ivy.mark
    decide +kernel
  · unfold Ivy.mark
    decide +kernel
  intro j l h
  have p : j=4 ∨ j=5 ∨ j=6 := by omega
  rcases p with rfl | rfl | rfl <;> unfold Ivy.mark <;> decide +kernel

theorem sampleSigns :
    total sample 0 11 - 270*11 = 5778 ∧
    billGap word (Height sample 30 9 1652) 34 29 1652 2 3 7 = -5964 ∧
    charge word (Height sample 30 9 1652) 34 29 1652 2 4956 0 3 7 = -1 ∧
    charge word (Height sample 30 9 1652) 34 29 1652 2 4956 0 7 14 = 5779 := by
  decide +kernel

end E612.WindowAudit
#check @E612.WindowAudit.countEq
#print axioms E612.WindowAudit.countEq
#check @E612.WindowAudit.allFour
#print axioms E612.WindowAudit.allFour
#check @E612.WindowAudit.nine
#print axioms E612.WindowAudit.nine
#check @E612.WindowAudit.unmarkedDebt
#print axioms E612.WindowAudit.unmarkedDebt
#check @E612.WindowAudit.ceiling
#print axioms E612.WindowAudit.ceiling
#check @E612.WindowAudit.threshold
#print axioms E612.WindowAudit.threshold
#check @E612.WindowAudit.twelve
#print axioms E612.WindowAudit.twelve
#check @E612.WindowAudit.cliffSigns
#print axioms E612.WindowAudit.cliffSigns
#check @E612.WindowAudit.sampleInput
#print axioms E612.WindowAudit.sampleInput
#check @E612.WindowAudit.sampleGap
#print axioms E612.WindowAudit.sampleGap
#check @E612.WindowAudit.sampleSigns
#print axioms E612.WindowAudit.sampleSigns
