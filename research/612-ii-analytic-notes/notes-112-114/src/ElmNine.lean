import ElmMidNine
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false
theorem nine (ht : 54≤t)  : Seed 9 t := by
  let p0:=((t*26+14)/17)
  let p1:=((t*26+14)/17)
  let p2:=((t*26+19)/17)
  let p3:=((t*26+5)/17)
  let p4:=((t*26+13)/17)
  let p5:=((t*26+6)/17)
  let p6:=((t*26+12)/17)
  let T:=t*26+11-2*(p0+p1+p2+p3+p4+p5+p6)
  let A:=T/2
  let B:=T-A
  have b : 87≤17*T-78*t ∧ 17*T-78*t≤181 := by
    rcases (show (0≤t*26%17 ∧ t*26%17≤2) ∨ t*26%17=3 ∨ t*26%17=4 ∨ (5≤t*26%17 ∧ t*26%17≤10) ∨ t*26%17=11 ∨ (12≤t*26%17 ∧ t*26%17≤14) ∨ (15≤t*26%17 ∧ t*26%17≤16) by omega) with rem|rem|rem|rem|rem|rem|rem
    · have e0 : p0=t*26/17+0 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*26/17+0 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*26/17+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*26/17+0 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*26/17+0 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*26/17+0 := by unfold p5;apply floorAt (by decide) <;> omega
      have e6 : p6=t*26/17+0 := by unfold p6;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5,e6];omega
    · have e0 : p0=t*26/17+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*26/17+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*26/17+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*26/17+0 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*26/17+0 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*26/17+0 := by unfold p5;apply floorAt (by decide) <;> omega
      have e6 : p6=t*26/17+0 := by unfold p6;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5,e6];omega
    · have e0 : p0=t*26/17+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*26/17+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*26/17+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*26/17+0 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*26/17+1 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*26/17+0 := by unfold p5;apply floorAt (by decide) <;> omega
      have e6 : p6=t*26/17+0 := by unfold p6;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5,e6];omega
    · have e0 : p0=t*26/17+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*26/17+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*26/17+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*26/17+0 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*26/17+1 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*26/17+0 := by unfold p5;apply floorAt (by decide) <;> omega
      have e6 : p6=t*26/17+1 := by unfold p6;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5,e6];omega
    · have e0 : p0=t*26/17+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*26/17+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*26/17+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*26/17+0 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*26/17+1 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*26/17+1 := by unfold p5;apply floorAt (by decide) <;> omega
      have e6 : p6=t*26/17+1 := by unfold p6;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5,e6];omega
    · have e0 : p0=t*26/17+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*26/17+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*26/17+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*26/17+1 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*26/17+1 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*26/17+1 := by unfold p5;apply floorAt (by decide) <;> omega
      have e6 : p6=t*26/17+1 := by unfold p6;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5,e6];omega
    · have e0 : p0=t*26/17+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*26/17+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*26/17+2 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*26/17+1 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*26/17+1 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*26/17+1 := by unfold p5;apply floorAt (by decide) <;> omega
      have e6 : p6=t*26/17+1 := by unfold p6;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5,e6];omega
  have e : valid 9 t 2 T:=by
    apply midNine ht (by omega)
    by_cases high : 59≤t
    · omega
    rcases (show t=54 ∨ t=55 ∨ t=56 ∨ t=57 ∨ t=58 by omega)
      with z|z|z|z|z <;> subst t <;> simp [T,p0,p1,p2,p3,p4,p5,p6] <;> omega
  apply plant e (m:=7) _ (by decide)
  apply Spine.wrap (m:=6) (j:=2) (p:=p0)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,p6,T,bound]) <;> omega
  apply Spine.wrap (m:=5) (j:=2) (p:=p1)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,p6,T,bound]) <;> omega
  apply Spine.wrap (m:=4) (j:=1) (p:=p2)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,p6,T,bound]) <;> omega
  apply Spine.wrap (m:=3) (j:=3) (p:=p3)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,p6,T,bound]) <;> omega
  apply Spine.wrap (m:=2) (j:=3) (p:=p4)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,p6,T,bound]) <;> omega
  apply Spine.wrap (m:=1) (j:=4) (p:=p5)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,p6,T,bound]) <;> omega
  apply Spine.wrap (m:=0) (j:=4) (p:=p6)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,p6,T,bound]) <;> omega
  apply Spine.core
  · simp +arith [bound];omega
  simp +arith [A,B,T]
end E612.Elm
