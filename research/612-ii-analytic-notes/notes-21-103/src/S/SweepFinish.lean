import SweepSupport
import SweepLift
namespace E612.Sweep
open Seams Spine Ledger Spacing Loop
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r v w b t l : Int} {i j k n : Nat} {a u : Ledger.Seq} {ws : List Int}

variable {f m g : Nat} {s : Scale r}
def bill (r : Int) (a u : Ledger.Seq) (i k : Nat) :=
  offered r (a (i+1)) (a i) + 4044300*42700*rent u i (3*k) +
    offered r (a (i+3*k)) (a (i+3*k+1))

theorem strict (d : Word r a u) (h : Fault s a u n i f m g) :
    bill r a u (i+3+3*f) m<0 := by
  have b := h.route.middle;have c := h.middle
  have p0 : chain r a (i+3) f := fun j e => b j (by omega)
  have p2 : chain r a (i+3+3*f+3*m) g := by
    rw [show i+3+3*f+3*m=i+3+3*(f+m) by omega]
    exact segment b (by omega)
  have l := frontSide d p0 c.before c.gateL
  have v := backSide d p2 c.after c.gateR
  have e := negative d h
  unfold paid at e
  rw [show 3*(f+m+g)=3*f+3*m+3*g by omega,splice,splice u (i+3) (3*f) (3*m),
    ←Nat.add_assoc (i+3) (3*f) (3*m),←Nat.add_assoc (i+3) (3*f+3*m) (3*g),
    ←Nat.add_assoc (i+3) (3*f) (3*m)] at e
  apply Int.lt_of_mul_lt_mul_left (a:=denom r) _ (by have := d.hr;unfold denom;omega)
  unfold bill;grind

theorem tight (d : Word r a u) (h : Fault s a u n i f m g) :
    31*(m:Int) ≤ 75*r-124-9*((2*guarantee r)/42700) := by
  obtain ⟨c,v,e,t⟩ := negativeBody d h
  have u0 := travelAll d c
  have u1 := zones d v
  have u2 := zones d e
  rw [show i+3+3*f+3*(m-1)+3=i+3+3*f+3*m by have := h.middle.pos;omega] at u2
  unfold score at t
  omega

theorem joint (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (bad : HalfCore.total a 0 n<9*r*n) :
    ∃ (s : Scale r), ∃ i f m g j, Fault s a u n i f m g ∧
     paid r a u (i+3) (f+m+g)<0 ∧ bill r a u (i+3+3*f) m<0 ∧
     score r a u (i+3+3*f) m<0 ∧ account r a u (i+3+3*f) m<0 ∧
     31*(m:Int) ≤ 75*r-124-9*((2*guarantee r)/42700) ∧ j<m ∧
     (let l := i+3+3*f+3*j
      event r a u l ∧ Red r a u l ∧
      inside r (a (l+1)) (a (l+3)) (u (l+1)) (u (l+2)) (u (l+3))) := by
  obtain ⟨s,i,f,m,g,j,h,a1,a2,a3,a4,a5⟩ := obstruction hr ha hu tr cc pa pu bad
  have d := Balance.fromPhysical hr ha hu tr cc
  exact ⟨s,i,f,m,g,j,h,a1,strict d h,a2,a3,tight d h,a4,a5⟩

def firstBank (r x L p q w : Int) : Prop := p+q+w<27 → 11*(r-1)<2*x

theorem accumulate {A B C D n j e f : Int}
    (a : Path r (firstBank r) A B C D n j e f) :
    face r A B-face r C D≤148*j := by
  induction a with
  | nil => omega
  | hop s b t ih =>
    have := incline s b
    omega

theorem recover {A B C D n j e f : Int}
    (a : Path r (firstBank r) A B C D n j e f) (x : C≤A) (y : D≤B) :
    A-C+8*(B-D) ≤37*j ∧
    (4*A+20*B≤57*r → 2*(A-C)+13*(B-D)≤37*j) := by
  have := accumulate a
  unfold face at *;omega
end E612.Sweep
