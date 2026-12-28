import Channel
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

variable {H e b : Int}
theorem middle (s : Word r a u) (h : Stretch r a i k H) (cap : H≤2*r)
    (rate : b≤26 ∨ H≤r ∧ b≤27) :
    (3*b-54)*(k:Int)-18-post a i+post a (i+3*k)+u (i+1)+u (i+3*k+1)
        ≤2*rent u i (3*k+1) := by
  induction k generalizing i with
  | zero => simp [rent,HalfCore.total];omega
  | succ k ih =>
    have f := first s h cap
    have g : b≤amount u i := by omega
    have c := along s i
    have v := ih (trim (j:=1) h (by omega))
    rw [Nat.mul_one] at v
    rw [show 3*(k+1)+1=3+(3*k+1) by omega,splice,three]
    rw [show i+3*(k+1)=i+3+3*k by omega,Int.natCast_succ,Int.mul_add]
    unfold amount at c g
    rw [show i+3+1=i+4 by omega] at v
    omega

theorem internal (s : Word r a u) (e1 : 9≤e) (sz : a (i+1)≤r+e-9)
    (cap : a (i+1)≤2*r) :
    (¬mark r a i → post a i≤u (i+1)+e) ∧
    (¬mark r a (i+1) → -post a i≤u (i+1)+e) := by
  have := s.hr
  have := s.triple i
  unfold mark lit post
  rw [show i+1+1=i+2 by omega]
  omega

theorem deep (s : Word r a u) (h : Stretch r a i (k+2) H) (cap : H≤2*r)
    (rate : b≤26 ∨ H≤r ∧ b≤27) (e1 : 9≤e) (sz : H≤r+e-9) :
    (3*b-54)*(k:Int)-14-2*e ≤ 2*rent u i (3*(k+2)+1) := by
  have f := (first s h cap).2.2
  unfold amount at f
  have j : Stretch r a (i+3) k H := by simpa using trim (j:=1) (m:=k) h (by omega)
  have v := middle s j cap rate
  have x := j.small 0 (by omega)
  simp only [Nat.mul_zero,Nat.add_zero] at x
  have y := j.small k (by omega)
  have bl : ¬mark r a (i+3) := by simpa using h.clearR 0 (by omega)
  have br : ¬mark r a (i+3+3*k+1) := by
    rw [show i+3+3*k=i+3*(k+1) by omega]
    exact h.clearL _ (by omega)
  have a1 := (internal (i:=i+3) s e1 (by omega) (by omega)).1 bl
  have a2 := (internal (i:=i+3+3*k) s e1 (by omega) (by omega)).2 br
  have t : Stretch r a (i+3+3*k) (0+1) H := by
    rw [show i+3+3*k=i+3*(k+1) by omega]
    exact trim h (by omega)
  have z := (first s t cap).2.2
  unfold amount at z
  rw [show 3*(k+2)+1=3+((3*k+1)+3) by omega,splice,three,splice,three]
  rw [show i+3+(3*k+1)=i+3+3*k+1 by omega]
  simp only [Nat.add_assoc,Nat.reduceAdd] at z ⊢
  omega

theorem wide (s : Word r a u) (h : Stretch r a i k H) (cap : H≤2*r) :
    12*(k:Int)-r-40≤rent u i (3*k+1) := by
  have := s.hr
  cases k with
  | zero => have := normal s h cap; omega
  | succ k =>
    cases k with
    | zero => have := normal s h cap;omega
    | succ k =>
      have t := deep (e:=r+9) (b:=26) s h cap (.inl (by omega)) (by omega) (by omega)
      rw [show k+2=k+1+1 by omega] at t
      omega

theorem narrow (s : Word r a u) (h : Stretch r a i k H) (cap : H≤r) :
    27*(k:Int)-86≤2*rent u i (3*k+1) := by
  have := s.hr
  cases k with
  | zero => have := normal s h (by omega); omega
  | succ k =>
    cases k with
    | zero => have := normal s h (by omega);omega
    | succ k =>
      have t := deep (e:=9) (b:=27) s h (by omega) (.inr ⟨cap,by omega⟩) (by omega) (by omega)
      rw [show k+2=k+1+1 by omega] at t
      omega
end E612.Spacing
