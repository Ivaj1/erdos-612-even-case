import CoralCross
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

variable {l l' : List Int}

inductive Weave (r : Int) : Int → Int → Int → Int → List Int → Prop where
| stop {x L : Int} (e : x+13*L≤26*r) (d : L≤x) : Weave r x L x L []
| node {x L y z R p q A B : Int} {l : List Int}
    (s : Window r L x y z R p q 1) (t : regular p q 1)
    (d : z≤R) (e : x+13*L≤26*r) (f : x≤(2*r-L)*p) (cc : triple r L x y z p q)
    (tail : Weave r R z A B l) : Weave r x L A B (p::l)

theorem eqWeave (s : Weave r x L A B l) (i : X=x) (j : Y=L) (a : C=A)
    (b : D=B) (e : l'=l) : Weave r X Y C D l' := by rwa [i,j,a,b,e]

theorem sew (s : Weave r x L A B l) (u : Weave r A B C D l') :
    Weave r x L C D (l++l') := by
  induction s with
  | stop e d => exact u
  | node s t d e f h _ ih => exact .node s t d e f h (ih u)

theorem edgeEnd (s : Weave r x L A B l) : A+13*B≤26*r ∧ B≤A := by
  induction s with
  | stop e d => exact ⟨e,d⟩
  | node _ _ _ _ _ _ _ ih => exact ih

theorem node1 (s : Window r L x y z R p q 1) (t : regular p q 1) (d : z≤R)
    (e : x+13*L≤26*r) : Weave r x L R z [p] :=
  .node s t d e ((cap s t d).1.mpr e) (reinforce s t d e).1 (.stop ((cap s t d).2 e) d)

def run (p a : Int) := List.replicate a.toNat p

theorem headRun (d : 0≤a) : run p (a+1) = p::run p a := by
  unfold run
  rw [show (a+1).toNat=a.toNat+1 by omega,List.replicate_succ]

theorem ordered (s : Sorted r x L a b) (e : x+13*L≤26*r) :
    Weave r x L (x-13*a-13*b) (L+a+2*b) (run 13 a++run 12 b) := by
  induction s with
  | stop ok lo hi => simpa [run] using Weave.stop e hi
  | @first x L a b v tail ih =>
    have :=(required (forget tail)).2.2.1
    have d:=node1 v.1 (by unfold regular;omega) v.2 e
    have t:=sew d (ih (edgeEnd d).1)
    apply eqWeave t <;> try omega
    rw [headRun this];rfl
  | @last x L b v tail ih =>
    have :=(required (forget tail)).2.2.2.1
    have d:=node1 v.1 (by unfold regular;omega) v.2 e
    have t:=sew d (ih (edgeEnd d).1)
    apply eqWeave t <;> try omega
    rw [headRun this];rfl

theorem spanOrder (hr : 16≤r) (s : Span r x L a b) (e : x+13*L≤26*r) :
    Weave r x L (x-13*a-13*b) (L+a+2*b) (run 13 a++run 12 b) :=
  ordered (sortSpan hr s) e

theorem turns (hr : 16≤r) (s : Gblock r x L g) (e : x+13*L≤26*r) :
    Weave r x L (x-12*g) (L-g) (run 14 g) := by
  have aux (n : Nat) (x L g : Int) (z : g=n) (s : Gblock r x L g) (e : x+13*L≤26*r) :
      Weave r x L (x-12*g) (L-g) (run 14 g) := by
    induction n generalizing x L g with
    | zero =>
      have :=s.2.2
      rw [show g=0 by omega]
      simpa [run] using Weave.stop e (show L≤x by omega)
    | succ n ih =>
      obtain ⟨v,u⟩:=turnDown hr s (by omega)
      have d:=node1 v.1 (by unfold regular;omega) v.2 e
      have t:=sew d (ih _ _ _ (by omega) u (edgeEnd d).1)
      apply eqWeave t <;> try omega
      exact (show run 14 g=14::run 14 (g-1) by
        simpa using headRun (p:=14) (a:=g-1) (by omega))
  exact aux g.toNat _ _ _ (by have:=s.1;omega) s e
end E612.Coral
