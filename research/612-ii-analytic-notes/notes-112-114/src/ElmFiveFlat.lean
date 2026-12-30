import ElmMidFive
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

set_option linter.unusedSimpArgs false
theorem fiveflat (ht : 22≤t) (hs : t*14%9=0 ∨ t*14%9=1 ∨ t*14%9=2 ∨ t*14%9=8) : Seed 5 t := by
  let p0:=((t*14+6)/9)
  let p1:=((t*14+6)/9)
  let p2:=((t*14+6)/9)
  let T:=t*14+5-2*(p0+p1+p2)
  let A:=T/2
  let B:=T-A
  have b : 36≤9*T-42*t ∧ 9*T-42*t≤57 := by
    rcases (show (0≤t*14%9 ∧ t*14%9≤2) ∨ t*14%9=8 by omega) with rem|rem
    · have e0 : p0=t*14/9+0 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*14/9+0 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*14/9+0 := by unfold p2;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2];omega
    · have e0 : p0=t*14/9+1 := by unfold p0;apply floorAt (by decide) <;> omega
      have e1 : p1=t*14/9+1 := by unfold p1;apply floorAt (by decide) <;> omega
      have e2 : p2=t*14/9+1 := by unfold p2;apply floorAt (by decide) <;> omega
      unfold T;rw [e0,e1,e2];omega
  have e : valid 5 t 2 T:=by
    apply midFive ht (by decide) (by omega)
    by_cases high : 35≤t
    · omega
    rcases (show t=22 ∨ t=23 ∨ t=24 ∨ t=25 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=29 ∨ t=30 ∨ t=31 ∨ t=32 ∨ t=33 ∨ t=34 by omega)
      with z|z|z|z|z|z|z|z|z|z|z|z|z <;> subst t <;> simp [T,p0,p1,p2] at hs ⊢ <;> omega
  apply plant e (m:=3) _ (by decide)
  apply Spine.wrap (m:=2) (j:=2) (p:=p0)
  · constructor <;> (try simp only [p0,p1,p2,T,bound]) <;> omega
  apply Spine.wrap (m:=1) (j:=2) (p:=p1)
  · constructor <;> (try simp only [p0,p1,p2,T,bound]) <;> omega
  apply Spine.wrap (m:=0) (j:=2) (p:=p2)
  · constructor <;> (try simp only [p0,p1,p2,T,bound]) <;> omega
  apply Spine.core
  · simp +arith [bound];omega
  simp +arith [A,B,T]
end E612.Elm
