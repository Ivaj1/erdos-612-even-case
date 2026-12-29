import BeamSlack
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {v C : Int}

def ask (D E : Rat) := if E≤0 then 0 else min 1 (max 0 (D/E))

theorem cap (D E : Rat) : ask D E≤1 := by
  unfold ask;simp only [Rat.min_def,Rat.max_def];grind

theorem need {D E : Rat} (h : 0≤E) (v : D≤E) : ask D E*E=max 0 D := by
  unfold ask
  split
  next l =>
    simp only [Rat.max_def];grind
  next b =>
    have hp : 0<E := by grind
    have eq := Rat.div_mul_cancel (a:=D) (b:=E) (by grind)
    have hi : D/E≤1 := Rat.le_of_mul_le_mul_left (c:=E) (by grind) hp
    have lo : 0≤D/E ↔ 0≤D := by
      constructor
      · intro s;have := nn s h;grind
      intro s;apply Rat.le_of_mul_le_mul_left (c:=E) _ hp;grind
    simp only [Rat.min_def,Rat.max_def]
    grind

theorem both {D F E : Rat} (h : 0≤E) (v : D≤E) (w : F≤E) (l : D+F≤E) :
    ask D E+ask F E≤1 := by
  by_cases k : E≤0
  · unfold ask;rw [ite_eq_left k,ite_eq_left k];grind
  have := need h v
  have := need h w
  apply Rat.le_of_mul_le_mul_left (c:=E) _ (by grind)
  simp only [Rat.max_def] at *
  grind

def want (r y z R q w : Int) :=
  rate r*reserve r R z-(half 9 r y q z+U r z w)

def ticket (r x y z R p q w : Int) :=
  ask (want r y z R q w) (edge 9 r x p y q)

theorem budget (a : Arrival r L x y z R p q w) :
    0≤edge 9 r x p y q ∧ want r y z R q w≤edge 9 r x p y q := by
  have b := unmarked (T:=9) a.hr a.hp a.hq (by
    have:=a.hs;have:=a.tr;have:=a.hq;have:=a.hR;unfold sector at *;unfold lit;omega) a.first a.hx a.hy
  have := guarantee a
  unfold part at *
  unfold want;grind

theorem payIn (a : Arrival r L x y z R p q w) :
    rate r*reserve r R z ≤ part (ticket r x y z R p q w) 9 r x y z p q w := by
  have e := need (budget a).1 (budget a).2
  unfold part ticket
  rw [e];unfold want;simp only [Rat.max_def];grind

theorem split (a : Arrival r L x y z R p q w) (b : Arrival r z y x L C q p v) :
    ticket r x y z R p q w+ticket r y x L C q p v≤1 := by
  have e : edge 9 r y q x p=edge 9 r x p y q := by unfold edge;grind
  have l : C+L+x=27*r-9+v := by have:=b.tr;have:=b.b;omega
  have g0 : L+x+y=27*r-9+p := by have:=b.tr;omega
  have t := across (C:=C) a.hr a.hp a.hq b.hw a.hw a.hz a.hL (by have := b.hs;unfold sector at this ⊢;omega) a.hs a.first l g0 a.tr
    (by have:=a.tr;have:=a.b;omega)
  have := (money a.hr C L).2.1
  have := (money a.hr R z).2.1
  have e1 := Rat.mul_le_mul_of_nonneg_left
    (show reserve r C L+reserve r R z≤(four r v p q w L:Rat) by grind) (scaling a.hr).2.2
  have e2 := triple (p:=p) (w:=w) a.hr a.tr
  have e3 := mass (T:=9) (L:=L) (x:=x) (y:=y) (p:=p) (by omega) a.hr a.hp
  have e4 := mass (T:=9) (L:=x) (x:=y) (y:=z) (p:=q) (by have:=a.tr;omega) a.hr a.hq
  have e5 : U r L v=rate r*((r:Rat)*v-L) := by
    have h := (scaling a.hr).2.1
    have := congrArg (fun j => j*(v:Rat)) h
    have := congrArg (fun j => j*(v:Rat)*eps r) h
    unfold rate U X;grind
  have v0 := (budget b).2
  rw [e] at v0
  unfold ticket;rw [e]
  apply both (budget a).1 (budget a).2 v0
  unfold four at e1
  unfold want edge
  grind

end E612.Beam
