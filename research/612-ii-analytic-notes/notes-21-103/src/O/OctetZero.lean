import OctetLoss
namespace E612.Octet
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

theorem margin (s : Step r L x y z R p q w) (h : p+q+w=24) :
    Along p q r x L (-1) ∧ Along p q r R z (-1) := by
  have l := (short s).l13 (by omega)
  have p1 := s.hp;have w1 := s.hw
  have := Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q+p-w by omega)
  have := Int.mul_nonneg (show 0≤p by omega) (show 0≤q-13 by omega)
  have sq : 0≤(2*p-7)*(2*p-7) := by
    by_cases m : 0≤2*p-7
    · exact Int.mul_nonneg m m
    have := Int.mul_nonneg (show 0≤7-2*p by omega) (show 0≤7-2*p by omega)
    grind
  have e : p*(10-p-3*(q-12))-q≤ -1 := by grind
  have := endpoint s
  unfold Along;omega

theorem strictSide (s : Step r L x y z R p q w) (v : Position r x L p q w k A B)
    (h : p+q+w=24) : (q:Rat)*A<(p:Rat)*(A+B+2*q-24) := by
  have hr : (r:Rat)+3/2>0 := by have := Rat.intCast_le_intCast.mpr s.hr;grind
  have pos := Rat.inv_pos.mpr hr
  have e := Rat.mul_inv_cancel ((r:Rat)+3/2) (by grind)
  have := blend (d:=-((r:Rat)+3/2)⁻¹) s v (margin s h) (by grind)
  grind

theorem zeroSector (s : Step r L x y z R p q w) (v : Position r x L p q w k A B)
    (h : p+q+w=24) :
    A+B≤11 ∧ B<(w:Rat) ∧
    (B<1 → (3*A<20+10*B ∨ (5*A<36+9*B ∧ 5*(q-w)≤13*(q-p)))) := by
  obtain ⟨a,b,u⟩ := space s v
  have hp := s.hp;have hw := s.hw;have q0 := (short s).l13 (by omega)
  have z := Rat.intCast_le_intCast.mpr q0
  have t := congrArg (fun t : Int => (t:Rat)) h
  have p1 := Rat.intCast_le_intCast.mpr hp
  have w1 := Rat.intCast_le_intCast.mpr hw
  have i := strictSide s v h
  have j := strictSide (flip s) (reflect s v) (by omega)
  have e : A+B≤(p:Rat)+w := by
    have f := congrArg (fun r => r*(A+B)) t
    apply Rat.le_of_mul_le_mul_left _ (show 0<2*(q:Rat)-24 by grind)
    grind
  have e1 := nn (show 0≤(w:Rat) by grind) (show 0≤(p:Rat)+w-A-B by grind)
  have b0 : B<(w:Rat) := by
    have := congrArg (fun r => r*(w:Rat)) t
    by_cases l : (w:Rat)≤B
    · have := nn (show 0≤(q:Rat) by grind) (show 0≤B-(w:Rat) by grind);grind
    grind
  refine ⟨by grind,b0,?_⟩
  intro k
  have y := nn (show 0≤23-(q:Rat)-p by grind) (show 0≤A+B+2*q-24 by grind)
  by_cases d : q=13
  · subst q;left;grind
  right
  have q1 : 14≤q := by omega
  have := Rat.intCast_le_intCast.mpr q1
  refine ⟨?_,by omega⟩
  have := nn (show 0≤(q:Rat)-14 by grind) (show 0≤10*(q:Rat)-138+23*B by grind)
  by_cases b1 : 36+9*B≤5*A
  · have := nn (show 0≤2*(q:Rat)-23 by grind) (show 0≤5*A-36-9*B by grind)
    grind
  grind

theorem zeroOuter (s : Step r L x y z R p q w) (v : Position r x L p q w k A B)
    (h : p+q+w=24) (t : tilts A B a d) (k1 : B≠1) :
    a*((q:Rat)-w)-d*((q:Rat)-p)≤0 := by
  obtain ⟨_,b,c⟩ := zeroSector s v h
  obtain ⟨x,_,_,_,u,r1,r2⟩ := limits t
  have hp := s.hp;have hw := s.hw;have q0 := (short s).l13 (by omega)
  have y := Rat.intCast_le_intCast.mpr (show p≤q by omega)
  by_cases m : B<1
  · rcases c m with f|⟨f,i⟩
    · have := r1 m f
      have := Rat.mul_le_mul_of_nonneg_left
        (Rat.intCast_le_intCast.mpr (show q-w≤4*(q-p) by omega)) x
      have := nn (show 0≤d-4*a by grind) (show 0≤(q:Rat)-p by grind)
      grind
    have := nn (show 0≤5*d-13*a by have := r2 m f;grind) (show 0≤(q:Rat)-p by grind)
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr i) x
    grind
  have h1 : 1<B := by grind
  have w2 : 2≤w := by
    by_cases g : w≤1
    · have := Rat.intCast_le_intCast.mpr g;grind
    omega
  have := nn (show 0≤4*d-11*a by have := u h1;grind) (show 0≤(q:Rat)-p by grind)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (show 4*(q-w)≤11*(q-p) by omega)) x
  grind
end E612.Octet
