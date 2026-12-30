import SprigPrice
namespace E612.Sprig
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

open Alder (Data inside mapped periodicList)
def cost (r : Int) (X : Pt) := X.a-9*r

theorem work (r : Int) (m j l : Nat) :
    ((band r m j l).map (cost r)).sum=24*(l:Int) := by
  induction l generalizing j with
  | zero => simp [band]
  | succ l ih =>
    rw [band,List.map_append,List.sum_append,ih]
    simp only [row,pt,west,east,peakY,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

theorem amounts (r : Int) (m : Nat) :
    ((cycle r m).map (cost r)).sum=24*(m:Int)+34 := by
  simp only [cycle,List.map_append,List.sum_append,work]
  simp only [first,last,left,right,bend,aux,west,east,hTop,gap,peakY,ite_true,
     cost,pt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem endpoints (size : 407*(m:Int)+23≤r) (lo : 1≤m) :
    ∃ w, Data r 9 w ∧ Alternate r w ∧ (∀ i,w (i+(6*m+6))=w i) ∧
      total (fun i=>cost r (w i)) 1 (6*m+6)=24*(m:Int)+34 ∧
      total (fun i=>cost r (w i)) 3 (6*m)=24*(m:Int) ∧
      total (fun i=>cost r (w i)) 4 (6*m)= -13*(m:Int) := by
  have hr : 256≤r:=by omega
  obtain ⟨w,g,p,e⟩:=periodicList hr (by simp [cycle,first]) (circle hr size lo)
  have x:=(money hr size (show 0+m≤m by omega)).1
  have len : (cycle r m).length=6*m+6:=by
    simp only [cycle,List.length_append,x];simp [first,last];omega
  have alt:=alternate (whole hr size lo) len p e
  have t:=mapped (i:=1) w (cost r) (cycle r m) (by
    intro j h;rw [Nat.add_comm];exact e j h)
  rw [len] at p
  rw [len,amounts] at t
  have f:=inside w (cost r) (first r m) (band r m 0 m) (last r m) e
  rw [x,work,show (first r m).length=2 by rfl] at f
  refine ⟨w,g,alt,p,t,f,?_⟩
  have a : w 3=pt (west r m 0) 3 := by
    have h:=e 2 (by omega)
    cases m with
    | zero => omega
    | succ m => simpa [cycle,first,band,row] using h
  have b : w (3+6*m)=right r m m := by
    have h:=e (2+6*m) (by omega)
    unfold cycle at h
    rw [List.getElem_append_right (by simp [x,first];omega)] at h
    simp only [List.length_append,show (first r m).length=2 by rfl,x,Nat.sub_self] at h
    rw [show 3+6*m=2+6*m+1 by omega]
    exact h
  let c : Seq:=fun i=>cost r (w i)
  have z:=HalfCore.join c 3 (6*m) 1
  have j : total c 3 (6*m)=24*(m:Int):=f
  rw [j,total,total,total] at z
  dsimp only [c] at z
  rw [a,b] at z
  simp only [cost,pt,west,right,ite_true] at z
  rw [show (3:Nat)+1=4 by rfl] at z
  simp only [cost]
  omega
end E612.Sprig
