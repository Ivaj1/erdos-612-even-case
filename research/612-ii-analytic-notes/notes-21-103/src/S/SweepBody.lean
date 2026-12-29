import SweepRim
namespace E612.Sweep
open Seams Spine Ledger Spacing Loop
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r v w b t l : Int} {i j k n : Nat} {a u : Ledger.Seq} {ws : List Int}

variable {f m g : Nat} {s : Scale r}

def paid (r : Int) (a u : Ledger.Seq) (i k : Nat) :=
  leftArm r a i+denom r*rent u i (3*k)+rightArm r a (i+3*k)

def score (r : Int) (a u : Ledger.Seq) (i k : Nat) :=
  frontPay r a i+42700*rent u i (3*k)+backPay r a (i+3*k)

theorem exactCost (d : Word r a u) (i k : Nat) :
    paid r a u i k=debit r a u i k := by
  have := moment d i k
  rw [paid,tripleAmount]
  unfold debit leftArm rightArm arm denom diff at *
  grind

theorem negative (d : Word r a u) (h : Fault s a u n i f m g) :
    paid r a u (i+3) (f+m+g)<0 := by
  rw [exactCost d]
  have e := h.joint
  rw [←whole] at e
  have v := s.pos
  by_cases c : 0≤debit r a u (i+3) (f+m+g)
  · have := Int.mul_nonneg (show 0≤4*s.M by omega) c
    omega
  omega

theorem negativeBody (d : Word r a u) (h : Fault s a u n i f m g) :
    chain r a (i+3+3*f) m ∧ Red r a u (i+3+3*f) ∧ Red r a u (i+3+3*f+3*(m-1)) ∧
    score r a u (i+3+3*f) m<0 := by
  have b := h.route.middle;have c := h.middle;have pos := c.pos
  have p0 : chain r a (i+3) f := fun j e => b j (by omega)
  have p1 := segment (l:=f) (m:=m) b (by omega)
  have p2 : chain r a (i+3+3*f+3*m) g := by
    rw [show i+3+3*f+3*m=i+3+3*(f+m) by omega]
    exact segment b (by omega)
  have rb (j : Nat) (l : j<m) (v : dip u (i+3+3*f+3*j)) :
      Red r a u (i+3+3*f+3*j) := by
    exact ⟨p1 _ (by omega),by rw [show i+3+3*f+3*j+3=i+3+3*f+3*(j+1) by omega];exact p1 _ (by omega),v⟩
  refine ⟨p1,rb 0 pos c.first,rb _ (by omega) c.last,?_⟩
  have l := Loop.left d p0 c.before c.gateL
  have v := Loop.right d p2 c.after c.gateR
  have e := negative d h
  unfold paid at e
  rw [show 3*(f+m+g)=3*f+3*m+3*g by omega,splice,splice u (i+3) (3*f) (3*m),
    ←Nat.add_assoc (i+3) (3*f) (3*m),←Nat.add_assoc (i+3) (3*f+3*m) (3*g),
    ←Nat.add_assoc (i+3) (3*f) (3*m)] at e
  apply Int.lt_of_mul_lt_mul_left (a:=denom r) _ (by have := d.hr;unfold denom;omega)
  unfold score
  grind

def account (r : Int) (a u : Ledger.Seq) (i k : Nat) :=
  120*rent u i (3*k)+price r (a (i+1)) (a i)-price r (a (i+3*k+1)) (a (i+3*k))

theorem debt (d : Word r a u) (p : 0<k) (f : Red r a u i) (g : Red r a u (i+3*(k-1))) :
    42700*account r a u i k ≤ 120*score r a u i k := by
  have x := reserve (cut d f.f f.g) f.loss
  have y := g.loss;unfold dip at y
  have z := reserve (flip (cut d g.f g.g)) (by omega)
  rw [show i+3*(k-1)+3=i+3*k by omega,show i+3*(k-1)+4=i+3*k+1 by omega] at z
  unfold account score frontPay backPay price at *
  omega

end E612.Sweep
