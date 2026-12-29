import BeamStep
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {P Q W X Y Z e t J T D U V m : Rat}

theorem square (G F : Rat) (pg : P*G=P-X) (tr : X+Y+Z=27+(Q-9)*e)
    (lf : F=Z+(P-Q)*e) :
    P*(P*G*G+(2*(X+F)-27+9*e)*G) =
     (P*(1+e)-V0 Q Z e)*(P*(1+e)-V0 Q Z e)-
       (Y-27/2-(P-9/2)*e)*(Y-27/2-(P-9/2)*e) := by
  have h := congrArg (fun t => t*t) pg
  have := congrArg (fun t => t*(2*(X+F)-27+9*e)) pg
  have xx : X=27+(Q-9)*e-Y-Z := by grind
  rw [lf,xx] at *
  unfold V0;grind

theorem compare (G F : Rat) (hp : 1≤P) (pg : P*G=P-X)
    (tr : X+Y+Z=27+(Q-9)*e) (lf : F=Z+(P-Q)*e) (k : enoughP P Q W Z e) :
    P*G*G+(2*(X+F)-27+9*e)*G≤2*(1+e)*(P+Q+W-28+Z/2+(12-Q)*e) := by
  have := square G F pg tr lf
  have := sq (Y-27/2-(P-9/2)*e)
  unfold enoughP V0 at *
  apply Rat.le_of_mul_le_mul_left (c:=P) _ (by grind)
  grind

theorem estimate (a : Arrival r L x y z R p q w) (sz : z≤2*r)
    (e X Y Z : Rat) (he : 0<e) (hr : (r:Rat)*e=1)
    (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z) :
    enoughP p q w Z e := by
  have sc {u v : Int} (t : u≤v) : (u:Rat)*e≤(v:Rat)*e :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  obtain ⟨q7,m,q12,w2⟩:=size a
  obtain ⟨mm,v,b⟩:=height a
  have tt := congrArg (fun n : Int => (n:Rat)*e) a.tr
  have e0:=Rat.le_of_lt he
  have e16:=sc a.hr
  have e2:=sc sz
  have zz:=sc a.hz
  have y1:=sc v
  have y2:=sc b
  have y3:=sc (show 13*r+1≤y by have:=a.hw;omega)
  have hp:=Rat.intCast_le_intCast.mpr a.hp
  have hw:=Rat.intCast_le_intCast.mpr a.hw
  have tr : X+Y+Z=27+((q:Rat)-9)*e := by grind
  have first : (q:Rat)*X≤p*(2*q-Y) := by
    have := sc a.first
    have := congrArg (fun t => t*(q:Rat)) xe
    have := congrArg (fun t => t*(p:Rat)) ye
    have := congrArg (fun t => t*(p:Rat)*q) hr
    grind
  by_cases h : 29≤p+q+w ∨ 2≤w
  · apply typical (W:=(w:Rat)) q7 (by grind) (by grind) e0 (by grind) (by grind) (by grind)
      (by have := Rat.intCast_le_intCast.mpr m;grind) _ _ tr (by grind) (by grind) first
    · rcases h with t|t <;> have := Rat.intCast_le_intCast.mpr t <;> grind
    intro h12;rcases w2 h12 with t|t
    · have := sc t;grind
    have := Rat.intCast_le_intCast.mpr t;grind
  have w1 : w=1 := by have:=a.hw;omega
  have ql := q12 (by omega)
  have m1:=congrArg (fun i : Int => (i:Rat)) (show p+q=27 by omega)
  have last : (q:Rat)*Z≤2*q-Y := by
    have := sc a.last
    have := congrArg (fun t => t*(q:Rat)) ze
    have := congrArg (fun t => t*(q:Rat)) hr
    subst w;grind
  subst w
  exact corner ql (by grind) (by grind) e0 (by grind) (by grind) tr (by grind) (by grind) first last

end E612.Beam
