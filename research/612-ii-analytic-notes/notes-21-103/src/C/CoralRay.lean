import CoralWest
import CoralEast
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem leftRay (s : guards k e) :
    Road (165*k+e) upper (2222*k+14*e-3) (11*k-e-3)
      (1910*k+14*e-3) (35*k-e-3) (24*k) 0 := by
  apply eqRoad (travel (line0 s)) <;> grind

theorem rightRay (s : guards k e) :
    Road (165*k+e) upper (1104*k+e-3) (159*k+e-3)
      (511*k+e-3) (511*k+e-3) (-(30*k)) (30*k) := by
  have a:=travel (line2 s);have b:=travel (line3 s);have c:=travel (line4 s)
  have f:=travel (line5 s);have v:=travel (line6 s);have u:=travel (line7 s)
  simp +arith only at a b c f v u ⊢
  apply eqRoad (chain a (chain b (chain c (chain f (chain v u))))) <;> grind

theorem key (s : guards k e) :
    valid (165*k+e) (1910*k+14*e-3) (159*k+e-3-2) 0 := by
  unfold guards at s
  apply grant (by omega) _ (.inl rfl)
  unfold legal sector
  simp [gate]
  omega

theorem blocked (s : guards k e) :
    ¬valid (165*k+e) (1910*k+14*e-3) (35*k-e-3) 0 := by
  intro v
  have h:=(limits v (.inl rfl)).2.2.2.1
  unfold guards at s
  simp [gate] at h;omega

theorem noBridge (s : guards k e) :
    ¬Span (165*k+e) (1910*k+14*e-3) (35*k-e-3) 0 (62*k+e) := by
  intro v
  unfold guards at s
  have h:=(required v).2.2.2.2.2.2 (by omega)
  simp [gate] at h;omega

theorem entrySign (s : guards k e) : 6≤tag (165*k+e) (2222*k+14*e-3) (11*k-e-3) := by
  unfold guards at s
  let r:=165*k+e;let A:=2222*k+14*e-3;let B:=11*k-e-3
  have a : 16≤r := by unfold r;omega
  have b : 1≤B := by unfold B;omega
  have c : Beam.reach r A B=0 := by unfold Beam.reach r A B; omega
  have d : 13*r≤A-B := by unfold r A B;omega
  have d1:=Rat.intCast_le_intCast.mpr d;have a1:=Rat.intCast_le_intCast.mpr a
  have b1:=Rat.intCast_le_intCast.mpr b
  have z : Beam.reserve r A B≤r := by
    unfold Beam.reserve Beam.room Beam.pledge
    rw [c];simp only [Rat.max_def,Rat.min_def];grind
  have u : (3:Rat)≤need r A B := by
    apply Rat.le_of_mul_le_mul_left _ (positive a)
    have :=form a A B;grind
  have t:=superround (x:=need r A B) (y:=need r A B) (c:=6) (by grind)
  change 6≤twice (need r A B);omega
end E612.Coral
