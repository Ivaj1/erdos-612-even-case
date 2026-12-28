import Credit
/-! Closed local bound for the necessary expenditure at a free low. -/
namespace E612.Discharge
open HalfCore
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {r d M x y p q w a z L R : Int} {b u g v : Seq}

def tariff (p q w x y z : Int) :=
  (2*q-1)*z+2*p*max 0 (x-z)+2*w*max 0 (y-z)

def bill (p q w x y : Int) :=
  min (tariff p q w x y 0) (min (tariff p q w x y (max 0 x)) (tariff p q w x y (max 0 y)))

theorem tariffCovers (nz : 0≤z)
    (lm : 0≤L) (rm : 0≤R) (lp : L≤2*p) (rp : R≤2*w) (cap : L+R≤2*q-1) :
    L*x+R*y≤tariff p q w x y z := by
  have h (A B C : Int) (l : 0≤A) (p : A≤2*B) :
      A*C≤A*z+2*B*max 0 (C-z) := by
    have := Int.mul_nonneg l (show 0≤z+max 0 (C-z)-C by omega)
    have := Int.mul_nonneg (show 0≤2*B-A by omega) (show 0≤max 0 (C-z) by omega)
    grind
  have := h _ _ x lm lp
  have := h _ _ y rm rp
  have := Int.mul_nonneg (show 0≤2*q-1-(L+R) by omega) nz
  unfold tariff
  grind

theorem billCovers (lm : 0≤L) (rm : 0≤R) (lp : L≤2*p) (rp : R≤2*w)
    (cap : L+R≤2*q-1) : L*x+R*y≤bill p q w x y := by
  have v (z : Int) (e : 0≤z) := tariffCovers (x:=x) (y:=y) e lm rm lp rp cap
  have := v 0 (by decide)
  have := v (max 0 x) (by omega)
  have := v (max 0 y) (by omega)
  unfold bill
  omega

theorem collection (hq : 1≤q) (nz : 0≤a) (l : x≤a) (r : y≤a) :
    bill p q w x y≤(2*q-1)*a := by
  have t (z : Int) (h : x≤z) (u : y≤z) (v : z≤a) : tariff p q w x y z≤(2*q-1)*a := by
    have := Int.mul_nonneg (show 0≤2*q-1 by omega) (show 0≤a-z by omega)
    unfold tariff
    rw [show max 0 (x-z)=0 by omega,show max 0 (y-z)=0 by omega]
    grind
  unfold bill
  by_cases e : x≤y
  · have := t (max 0 y) (by omega) (by omega) (by omega); omega
  have := t (max 0 x) (by omega) (by omega) (by omega); omega

def free (b u : Seq) (j : Nat) : Prop :=
  b (j+2)<0 ∧ ¬chosen b u j ∧ ¬chosen b u (j+2)
noncomputable def keep (u b g : Seq) (j : Nat) :=
  if free b u j then
    -2*u (j+2)*g (j+2)-bill (u (j+1)) (u (j+2)) (u (j+3)) (g (j+1)) (g (j+3))
  else 0

variable {A : Seq}
theorem retain (s : Line r d M A u b g v) (j : Nat) (e : free b u j) :
    -g (j+2) ≤ keep u b g j := by
  have p := s.pair (j+1)
  have q := s.pair (j+2)
  have z := sign s (j+2)
  have := e.1
  simp only [Nat.add_assoc,Nat.reduceAdd] at p q
  have h := collection (p:=u (j+1)) (w:=u (j+3)) (a:= -g (j+2))
    (x:=g (j+1)) (y:=g (j+3)) (s.hu (j+2)) (by omega) (by omega) (by omega)
  unfold keep
  rw [ite_eq_left e]
  grind

theorem nonnegative (s : Line r d M A u b g v) (j : Nat) :
    0≤keep u b g j := by
  by_cases e : free b u j
  · have := retain s j e
    have := e.1
    have := sign s (j+2)
    omega
  exact Int.le_of_eq (ite_eq_right e).symm

def advance (f : Seq) (j : Nat) := f (j+2)

theorem accounts (s : Line r d M A u b g v)
    (cc : Checks r A u) :
    Account r d M (advance A) (advance u) (advance b) (advance g) (advance v) (keep u b g) := by
  refine ⟨⟨s.hr,s.hm,fun j=>s.hu (j+2),fun j=>s.width (j+2),
    fun j=>s.triple (j+2),fun j=>s.prod (j+2),fun j=>s.pair (j+2),
    fun j=>s.low (j+2),fun j=>s.high (j+2)⟩,fun j=>cc (j+2),?_,?_,?_⟩
  · intro j h
    unfold advance at h
    unfold keep
    exact ite_eq_right (fun v => (by have := v.1; omega))
  · intro j h
    have a : chosen b u (j+2) := h
    constructor
    · exact ite_eq_right (fun e => e.2.2 a)
    exact ite_eq_right (fun e => e.2.1 a)
  intro j ix neg L R l h c w cap
  unfold advance at *
  rw [show j-1+2=j+1 by omega] at c ⊢
  rw [show j+1+2=j+3 by omega] at w ⊢
  have t := s.prod (j+2)
  by_cases e : free b u j
  · have wb := billCovers (x:=g (j+1)) (y:=g (j+3)) l h c w cap
    unfold keep
    rw [ite_eq_left e]
    grind
  have p := s.pair (j+1)
  have q := s.pair (j+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at p q
  have x := sign s (j+2)
  have := Int.mul_nonneg l (show 0≤ -g (j+2)-g (j+1) by omega)
  have := Int.mul_nonneg h (show 0≤ -g (j+2)-g (j+3) by omega)
  have := Int.mul_nonneg (show 0≤2*u (j+2)-(L+R) by omega) (show 0≤ -g (j+2) by omega)
  unfold keep
  rw [ite_eq_right e]
  grind
end E612.Discharge
