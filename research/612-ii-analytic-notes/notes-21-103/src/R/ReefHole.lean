import ReefSum
namespace E612.Reef
open Bridge Harbor Link Hill
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r A B : Int} {i j n k m : Nat} {a u : Harbor.Seq}


structure Hole (M : Nat → Prop) (i g : Nat) : Prop where
  long : 4≤g
  left : M i
  right : M (i+g)
  none : ∀ l, 0<l → l<g → ¬M (i+l)

def arcs (a u : Harbor.Seq) (r : Int) (i : Nat) : Nat → Rat
 | 0 => 0
 | k+1 => E 9 r a u i+arcs a u r (i+1) k

theorem arcsEnd (a u : Harbor.Seq) (r : Int) (i k : Nat) :
    arcs a u r i (k+1)=arcs a u r i k+E 9 r a u (i+k) := by
  induction k generalizing i with
  | zero => simp [arcs];grind
  | succ k ih =>
    rw [arcs,ih,arcs,show i+1+k=i+(k+1) by omega];grind

theorem arcsAlong (s : Word 9 r a u) (i k : Nat) :
    bodySum a u r i (k+1)=back a u 9 r i+arcs a u r i k+Harbor.front a u 9 r (i+k) := by
  have d (j : Nat) : body a u r j=back a u 9 r j+Harbor.front a u 9 r j :=
    (mass (s.triple j) s.hr (s.hu j)).symm
  induction k generalizing i with
  | zero => simp [bodySum,arcs,d];grind
  | succ k ih =>
    rw [bodySum,ih,d,arcs,show i+(k+1)=i+1+k by omega]
    have h : E 9 r a u i=Harbor.front a u 9 r i+back a u 9 r (i+1) := rfl
    rw [h];grind

theorem arcsZero (s : Word 9 r a u) (i k : Nat)
    (h : ∀ j, j<k → ¬chooseMark r a (i+j+1)) :
    0≤arcs a u r i k := by
  induction k generalizing i with
  | zero => rw [arcs];grind
  | succ k ih =>
    have f := ih (i+1) (by
      intro j t
      rw [show i+1+j+1=i+(j+1)+1 by omega]
      exact h (j+1) (by omega))
    have v := h 0 (by omega)
    have w := s.ha (i+1);have z := s.ha (i+2)
    have hr := s.hr
    have e : 0≤E 9 r a u i := by
      apply unmarked hr (s.hu i) (s.hu (i+1)) _ (Harbor.pair s i) w z
      unfold chooseMark sector at v;unfold lit
      simp only [Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at v
      omega
    rw [arcs];grind

theorem pairOfEnds (s : Word 9 r a u) (c : chooseMark r a i)
    (v : ¬chooseMark r a (i+3)) :
    rate r*Beam.fundOut r a i ≤ back a u 9 r i+E 9 r a u i+E 9 r a u (i+1) := by
  have h := Beam.guarantee (Beam.obtainOut s c v)
  have d := mass (s.triple i) s.hr (s.hu i)
  unfold Beam.fundOut back E Harbor.edge
  simp only [Nat.add_assoc,Nat.reduceAdd]
  unfold part Harbor.edge at h
  grind

theorem otherEnd (s : Word 9 r a u) (v : ¬chooseMark r a i)
    (c : chooseMark r a (i+3)) :
    rate r*Beam.fundIn r a (i+3) ≤ E 9 r a u i+E 9 r a u (i+1)+Harbor.front a u 9 r (i+2) := by
  have h := Beam.guarantee (Beam.obtainIn s v c)
  have d := mass (s.triple (i+2)) s.hr (s.hu (i+2))
  unfold Beam.fundIn Harbor.front E Harbor.edge
  simp only [Nat.add_assoc,Nat.reduceAdd] at d ⊢
  unfold part Harbor.edge at h
  grind
end E612.Reef
