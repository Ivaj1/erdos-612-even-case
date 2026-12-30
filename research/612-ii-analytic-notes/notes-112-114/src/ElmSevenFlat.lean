import ElmMidSeven
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false
theorem sevenflat (ht : 36≤t) (hs : t*20%13=0 ∨ t*20%13=1 ∨ t*20%13=2 ∨ t*20%13=8 ∨ t*20%13=9 ∨ t*20%13=10 ∨ t*20%13=11 ∨ t*20%13=12) : Seed 7 t := by
  let p0:=((t*20+10)/13)
  let p1:=((t*20+10)/13)
  let p2:=((t*20+10)/13)
  let p3:=((t*20+10)/13)
  let p4:=((t*20+10)/13)
  let T:=t*20+9-2*(p0+p1+p2+p3+p4)
  let A:=T/2
  let B:=T-A
  have b : 67≤13*T-60*t ∧ 13*T-60*t≤137 := by
    rcases (show (0≤t*20%13 ∧ t*20%13≤2) ∨ (8≤t*20%13 ∧ t*20%13≤12) by omega) with rem|rem
    · have e0 : p0=t*20/13+0 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*20/13+0 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*20/13+0 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*20/13+0 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*20/13+0 := by unfold p4;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4];omega
    · have e0 : p0=t*20/13+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*20/13+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*20/13+1 := by unfold p2;apply floorAt (by decide) <;> omega
      have e3 : p3=t*20/13+1 := by unfold p3;apply floorAt (by decide) <;> omega
      have e4 : p4=t*20/13+1 := by unfold p4;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2,e3,e4];omega
  have e : valid 7 t 2 T:=by
    apply midSeven ht (by omega)
    by_cases high : 42≤t
    · omega
    rcases (show t=36 ∨ t=37 ∨ t=38 ∨ t=39 ∨ t=40 ∨ t=41 by omega)
      with z|z|z|z|z|z <;> subst t <;> simp [T,p0,p1,p2,p3,p4] at hs ⊢ <;> omega
  apply plant e (m:=5) _ (by decide)
  apply Spine.wrap (m:=4) (j:=2) (p:=p0)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,T,bound]) <;> omega
  apply Spine.wrap (m:=3) (j:=2) (p:=p1)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,T,bound]) <;> omega
  apply Spine.wrap (m:=2) (j:=2) (p:=p2)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,T,bound]) <;> omega
  apply Spine.wrap (m:=1) (j:=2) (p:=p3)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,T,bound]) <;> omega
  apply Spine.wrap (m:=0) (j:=2) (p:=p4)
  · constructor <;> (try simp only [p0,p1,p2,p3,p4,T,bound]) <;> omega
  apply Spine.core
  · simp +arith [bound];omega
  simp +arith [A,B,T]
end E612.Elm
