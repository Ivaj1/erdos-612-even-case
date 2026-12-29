import SweepWing
namespace E612.Sweep
open Seams
set_option maxHeartbeats 2600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F : Int}

-- n steps, cost j, count e of nonpositive steps, count f of nonnegative steps.
inductive Path (r : Int) (allow : Int → Int → Int → Int → Int → Prop) :
    Int → Int → Int → Int → Int → Int → Int → Int → Prop where
| nil {x L : Int} : Path r allow x L x L 0 0 0 0
| hop {L x y z R p q w C D n j e f : Int}
    (s : Step r L x y z R p q w) (ok : allow x L p q w)
    (t : Path r allow R z C D n j e f) : Path r allow x L C D (1+n)
      (p+q+w-27+j) ((if p+q+w≤27 then 1 else 0)+e) ((if p+q+w<27 then 0 else 1)+f)

def cheap (xx ll p q w : Int) : Prop := p+q+w≤28
def outer (r x ll pp qq ww : Int) : Prop := 7*(r-1)<x

variable {n j e f n' j' e' f' : Int} {ok : Int → Int → Int → Int → Int → Prop}

theorem join (a : Path r ok A B C D n j e f) (b : Path r ok C D E F n' j' e' f') :
    Path r ok A B E F (n+n') (j+j') (e+e') (f+f') := by
  induction a with
  | nil => simpa using b
  | hop s k t ih =>
    simpa only [Int.add_assoc] using Path.hop s k (ih b)

theorem drift (a : Path r cheap A B C D n j e f) :
    0≤n ∧ 0≤e ∧ e≤n ∧ 8*n+7*e≤A-B-(C-D) ∧ zone r A B≤zone r C D := by
  induction a with
  | nil => omega
  | hop s k t ih =>
    have := falls s k
    have := (ordered s k).1
    split <;> omega

theorem same (a : Path r cheap A B C D n j e f) (b : zone r A B=zone r C D) :
    (zone r A B=0 → C+n≤A) ∧
    (zone r A B=1 → C≤A ∧ B≤D) ∧
    (zone r A B=2 → B+n≤D) := by
  induction a with
  | nil => omega
  | hop s k t ih =>
    have z := ordered s k
    have h := drift t
    have v := z.2 (by omega)
    have w := ih (by omega)
    omega

theorem noReturn (a : Path r cheap A B C D n j e f) (b : Path r cheap C D E F n' j' e' f')
    (h : zone r A B=zone r E F) : zone r C D=zone r A B := by
  have := drift a;have := drift b;omega

theorem transfer (a : Path r (outer r) A B C D n j e f) :
    0≤n ∧ n≤e+f ∧ 2*e≤3*j+D-B ∧ 2*f≤5*j+D-B := by
  induction a with
  | nil => omega
  | hop s k t ih =>
    have := wing s k
    split <;> try split <;> omega
    all_goals omega

theorem excursion (a : Path r (outer r) A B C D n j e f) (b : D≤B) :
    n+B-D≤4*j ∧ 2*e+B-D≤3*j ∧ 2*f+B-D≤5*j := by
  have := transfer a
  omega

theorem interior (a : Path r cheap A B C D n j e f)
    (b : zone r A B=1) (c : zone r C D=1) :
    B+2*e≤D ∧ C+2*e≤A := by
  induction a with
  | nil => omega
  | hop s k t ih =>
    have z := ordered s k
    have h := drift t
    have v := (z.2 (by omega)).2.1 b
    have w := ih (by omega) c
    have := s.left;have := s.right;have := s.hw;have := s.hp;have := minimum_cap s
    split <;> omega

end E612.Sweep
