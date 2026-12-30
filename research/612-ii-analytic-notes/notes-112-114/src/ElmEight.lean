import ElmMidEight
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false
theorem eight (ht : 46≤t)  : Seed 8 t := by
  let p0:=((t*23+12)/15)
  let p1:=((t*23+6)/15)
  let p2:=((t*23+20)/15)
  let p3:=((t*23+12)/15)
  let p4:=((t*23+12)/15)
  let p5:=((t*23+20)/15)
  let T:=t*23+12-2*(p0+p1+p2+p3+p4+p5)
  let A:=T/2
  let B:=T-A
  have b : 60≤15*T-69*t ∧ 15*T-69*t≤144 := by
    rcases (show (0≤t*23%15 ∧ t*23%15≤2) ∨ (3≤t*23%15 ∧ t*23%15≤8) ∨ t*23%15=9 ∨ (10≤t*23%15 ∧ t*23%15≤14) by omega) with rem|rem|rem|rem
    · have e0 : p0=t*23/15+0 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*23/15+0 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*23/15+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*23/15+0 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*23/15+0 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*23/15+1 := by unfold p5;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5];omega
    · have e0 : p0=t*23/15+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*23/15+0 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*23/15+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*23/15+1 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*23/15+1 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*23/15+1 := by unfold p5;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5];omega
    · have e0 : p0=t*23/15+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*23/15+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*23/15+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*23/15+1 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*23/15+1 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*23/15+1 := by unfold p5;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5];omega
    · have e0 : p0=t*23/15+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*23/15+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*23/15+2 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*23/15+1 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*23/15+1 := by unfold p4;apply floorAt (by decide) <;> omega
      have e5 : p5=t*23/15+2 := by unfold p5;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4,e5];omega
  have e : valid 8 t 2 T:=by
    apply midEight ht (by omega)
    by_cases high : 50≤t
    · omega
    rcases (show t=46 ∨ t=47 ∨ t=48 ∨ t=49 by omega)
      with z|z|z|z <;> subst t <;> simp [T,p0,p1,p2,p3,p4,p5] <;> omega
  apply plant e (m:=6) _ (by decide)
  apply Spine.wrap (m:=5) (j:=2) (p:=p0)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,T,bound]) <;> omega
  apply Spine.wrap (m:=4) (j:=4) (p:=p1)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,T,bound]) <;> omega
  apply Spine.wrap (m:=3) (j:=2) (p:=p2)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,T,bound]) <;> omega
  apply Spine.wrap (m:=2) (j:=2) (p:=p3)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,T,bound]) <;> omega
  apply Spine.wrap (m:=1) (j:=2) (p:=p4)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,T,bound]) <;> omega
  apply Spine.wrap (m:=0) (j:=1) (p:=p5)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,p5,T,bound]) <;> omega
  apply Spine.core
  · simp +arith [bound];omega
  simp +arith [A,B,T]
end E612.Elm
