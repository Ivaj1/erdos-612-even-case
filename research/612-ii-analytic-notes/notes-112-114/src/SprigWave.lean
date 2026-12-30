import SprigCircle
namespace E612.Sprig
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

inductive Wave (r : Int) : List Pt → Prop
| nil : Wave r []
| next {X Y : Pt} {zs : List Pt} : X.k<r → r<Y.k → Wave r zs → Wave r (X::Y::zs)

theorem Wave.cat {xs ys : List Pt} (a : Wave r xs) (b : Wave r ys) :
    Wave r (xs++ys) := by
  induction a with
  | nil => exact b
  | next x y _ k => exact .next x y k

theorem Wave.atIndex {xs : List Pt} (a : Wave r xs) (i : Nat) (f : i<xs.length) :
    (i%2=0 → xs[i].k<r) ∧ (i%2=1 → r<xs[i].k) := by
  induction a generalizing i with
  | nil => simp at f
  | @next X Y zs x y _ ih =>
    match i with
    | 0 => exact ⟨fun _=>x,by simp⟩
    | 1 => exact ⟨by simp,fun _=>y⟩
    | i+2 =>
      have a:=ih i (by simp at f;omega)
      simpa only [show (i+2)%2=i%2 by omega,List.getElem_cons_succ] using a

theorem waves (hr : 256≤r) (size : 407*(m:Int)+23≤r) (ok : j+l≤m) :
    Wave r (band r m j l) := by
  induction l generalizing j with
  | zero => exact .nil
  | succ l ih =>
    rw [band]
    apply Wave.cat _ (ih (by omega))
    refine .next ?_ ?_ (.next ?_ ?_ (.next ?_ ?_ .nil))
    all_goals simp only [pt,num,east,west,peakY];omega

theorem whole (hr : 256≤r) (size : 407*(m:Int)+23≤r) (lo : 1≤m) :
    Wave r (cycle r m) := by
  have x:=compare (x:=west r m m) (p:=37*(m:Int)+50)
    (by unfold west;omega) (by unfold west;omega) (by omega) (by unfold west num;omega) hr
  have l:=compare (x:=2*r-31) (p:=37*(m:Int)+50)
    (by omega) (by omega) (by omega) (by unfold num;omega) hr
  have X:=x.2;have L:=l.2
  simp only [west,pt,num] at X L
  have a : Wave r (first r m) := by
    refine .next ?_ ?_ .nil
    all_goals simp only [bend,left,east,peakY,pt,num];omega
  have b : Wave r (last r m) := by
    refine .next ?_ ?_ (.next ?_ ?_ .nil)
    all_goals simp only [right,ite_true,west,hTop,gap,aux,pt,num];omega
  exact (a.cat (waves hr size (show 0+m≤m by omega))).cat b

def Alternate (r : Int) (w : Nat → Pt) :=
  ∀ i, (w (2*i+1)).k<r ∧ r<(w (2*i+2)).k

theorem alternate {xs : List Pt} (a : Wave r xs) (n : xs.length=6*m+6)
    (p : ∀ i,w (i+xs.length)=w i) (e : ∀ i,∀ h:i<xs.length,w (i+1)=xs[i]) :
    Alternate r w := by
  have all (j : Nat) : (j%2=0 → (w (j+1)).k<r) ∧ (j%2=1 → r<(w (j+1)).k) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases f : j<xs.length
      · rw [e j f]
        exact a.atIndex j f
      have g:=ih (j-xs.length) (by omega)
      rw [show (j-xs.length)%2=j%2 by omega] at g
      have h:=p (j-xs.length+1)
      rw [show j-xs.length+1+xs.length=j+1 by omega] at h
      rw [h];exact g
  intro i
  exact ⟨(all (2*i)).1 (by omega),(all (2*i+1)).2 (by omega)⟩
end E612.Sprig
