import Current
namespace E612.Spacing
open Seams Ledger Spine Mixed
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

theorem tripleAmount (u : Ledger.Seq) (i k : Nat) : rent u i (3*k)=units u i k := by
  induction k generalizing i with
  | zero => simp [rent,HalfCore.total,units]
  | succ k ih =>
    rw [show 3*(k+1)=3+3*k by omega,splice,ih,three,units]

theorem clear (h : light u i k) : 0≤rent u i (3*k) := by
  induction k generalizing i with
  | zero => simp [rent,HalfCore.total]
  | succ k ih =>
    have y := h 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at y
    have t : light u (i+3) k := by
      intro j e
      rw [show i+3+3*j=i+3*(j+1) by omega]
      exact h _ (by omega)
    rw [show 3*(k+1)=3+3*k by omega,splice,three]
    have := ih t
    omega

def tax (s : Scale r) (A B : Int) :=
  Spine.f (r-1) s.M A (s.g A)-Spine.f (r-1) s.M B (s.g B)

theorem pay (s : Scale r) (v : Word r a u) (c : chain r a i k) :
    0≤16*s.M*rent u i (3*k)+tax s (a (i+1)) (a i)+tax s (a (i+3*k)) (a (i+3*k+1)) := by
  rw [tripleAmount]
  have h := travel v s c
  have f := congrArg (fun t : Int => 16*s.M*t) (moment v i k)
  have hr := v.hr
  apply Int.le_of_mul_le_mul_left (a:=3*r-1) _ (by omega)
  unfold height T val at h
  unfold diff at f
  unfold tax
  grind

theorem limited (s : Scale r) (hr : 16≤r) (h : band r x y) (hx : 1≤x) (hy : 1≤y) :
    tax s x y≤s.M*(14*(r-1)) := by
  have b : band (r-1+1) x y := by simpa
  exact magnitude (by omega) s.pos hx hy b
    (s.rule _ hx (by unfold band at h;omega)) (s.rule _ hy (by unfold band at h;omega))

theorem center (v : Word r a u) (c : chain r a i k) (l : gate r a i) (t : gate r a (i+3*k)) :
    -7*(r-1) ≤ 4*rent u i (3*k) := by
  obtain ⟨s⟩ := Spine.scaleExists v.hr
  have p := pay s v c
  have h := limited s v.hr l (v.ha _) (v.ha _)
  have f : band r (a (i+3*k)) (a (i+3*k+1)) := by
    unfold gate band at t
    unfold band;omega
  have g := limited s v.hr f (v.ha _) (v.ha _)
  have := s.pos
  apply Int.le_of_mul_le_mul_left (a:=4*s.M) _ (by omega)
  grind

theorem component (v : Word r a u) (c : chain r a i k) :
    -7*(r-1) ≤ 4*rent u i (3*k) := by
  have hr := v.hr
  by_cases h : ∃ j, j<k ∧ dip u (i+3*j)
  · obtain ⟨l,m,f,g,h1,h2,t1,t2⟩ := firstLast h
    have b := (force v c (by omega : l<k) h1).1
    have e := (force v c g h2).2
    have left : light u i l := by
      intro j z
      have := t1 j z; unfold dip at this;omega
    have right : light u (i+3*(m+1)) (k-(m+1)) := by
      intro j z
      rw [show i+3*(m+1)+3*j=i+3*(m+1+j) by omega]
      have := t2 (m+1+j) (by omega) (by omega);unfold dip at this;omega
    have mid := center v (segment (l:=l) (m:=m+1-l) c (by omega)) b (by
      rw [show i+3*l+3*(m+1-l)=i+3*(m+1) by omega];exact e)
    have := clear left;have := clear right
    rw [show 3*k=3*l+(3*(m+1-l)+3*(k-(m+1))) by omega,splice,splice,
        show i+3*l+3*(m+1-l)=i+3*(m+1) by omega]
    omega
  have t : light u i k := by
    intro j b
    have z : ¬dip u (i+3*j) := fun t => h ⟨j,b,t⟩
    unfold dip at z;omega
  have := clear t;omega
end E612.Spacing
