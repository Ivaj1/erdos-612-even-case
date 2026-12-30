import ElmShift
import ElmMid
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false


theorem floorAt {D M J : Int} (p : 0<M) (l : J*M≤D) (h : D<(J+1)*M) : D/M=J := by
  have a:=(Int.le_ediv_iff_mul_le p).mpr l
  have b:=(Int.ediv_lt_iff_lt_mul p).mpr h
  omega

theorem six (ht : 30≤t)  : Seed 6 t := by
  let p0:=((t*17+11)/11)
  let p1:=((t*17+9)/11)
  let p2:=((t*17+5)/11)
  let p3:=((t*17+14)/11)
  let T:=t*17+8-2*(p0+p1+p2+p3)
  let A:=T/2
  let B:=T-A
  have b : 38≤11*T-51*t ∧ 11*T-51*t≤65 := by
    rcases (show (0≤t*17%11 ∧ t*17%11≤1) ∨ (2≤t*17%11 ∧ t*17%11≤5) ∨ (6≤t*17%11 ∧ t*17%11≤7) ∨ (8≤t*17%11 ∧ t*17%11≤10) by omega) with rem|rem|rem|rem
    · have e0 : p0=t*17/11+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*17/11+0 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*17/11+0 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*17/11+1 := by unfold p3;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3];omega
    · have e0 : p0=t*17/11+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*17/11+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*17/11+0 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*17/11+1 := by unfold p3;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3];omega
    · have e0 : p0=t*17/11+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*17/11+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*17/11+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*17/11+1 := by unfold p3;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3];omega
    · have e0 : p0=t*17/11+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*17/11+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*17/11+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*17/11+2 := by unfold p3;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3];omega
  have e : valid 6 t 2 T:=by
    apply mid ht (by omega)
    by_cases high : 37≤t
    · omega
    rcases (show t=30 ∨ t=31 ∨ t=32 ∨ t=33 ∨ t=34 ∨ t=35 ∨ t=36 by omega)
      with a|a|a|a|a|a|a <;> subst t <;> simp [T,p0,p1,p2,p3]
  apply plant e (m:=4) _ (by decide)
  apply Spine.wrap (m:=3) (j:=1) (p:=p0)
  · constructor <;> (try simp only [p0,p1,p2,p3,T,bound]) <;> omega
  apply Spine.wrap (m:=2) (j:=1) (p:=p1)
  · constructor <;> (try simp only [p0,p1,p2,p3,T,bound]) <;> omega
  apply Spine.wrap (m:=1) (j:=2) (p:=p2)
  · constructor <;> (try simp only [p0,p1,p2,p3,T,bound]) <;> omega
  apply Spine.wrap (m:=0) (j:=1) (p:=p3)
  · constructor <;> (try simp only [p0,p1,p2,p3,T,bound]) <;> omega
  apply Spine.core
  · simp +arith [bound];omega
  simp +arith [A,B,T]
end E612.Elm
