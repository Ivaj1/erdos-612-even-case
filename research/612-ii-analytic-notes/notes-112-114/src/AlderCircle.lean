import AlderBand
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

def headD (r : Int) := pt (27*r-9) (27*r-9+(2*r-12))
def tailD (r : Int) (m : Nat) := pt (27*r-9) (27*r-9+west r m m)
def cycle (r : Int) (m : Nat) :=
  [headD r,left r m 0] ++ band r m 0 m ++ [right r m m,tailD r m]

theorem circle (hr : 256≤r) (size : 256*(m:Int)≤r) (ok : 1≤m) :
    Scan r 9 (tailD r m) (headD r) (cycle r m) (tailD r m) (headD r) := by
  have main:=live hr size (show 0+m≤m by omega)
  rw [Nat.zero_add] at main
  have h : Good r 9 (headD r) ∧ (headD r).k=1 :=
    easy hr (by omega) (by omega) (by omega)
  have t : Good r 9 (tailD r m) ∧ (tailD r m).k=1 :=
    easy hr (by omega) (by omega) (by unfold west;omega)
  have a : Good r 9 (left r m 0) ∧ (left r m 0).k=1 := by
    simp only [left,ite_true]
    exact easy hr (by omega) (by omega) (by unfold west;omega)
  have b : Good r 9 (right r m m) ∧ (right r m m).k=1 := by
    simp only [right,ite_true]
    exact easy hr (by unfold west;omega) (by unfold west;omega) (by unfold east;omega)
  have f : Good r 9 (right r m 0) ∧ (right r m 0).k≤2*r-1:=by
    simp only [right,show (0=m)=False by simp [show 0≠m by omega],ite_false,west]
    exact ⟨info hr (by omega) (by omega) (by decide) (by unfold num;omega),by simp only [pt,num];omega⟩
  have g : Good r 9 (left r m m) ∧ (left r m m).k≤2*r-1:=by
    simp only [left,show (m=0)=False by simp [show m≠0 by omega],ite_false,east]
    exact ⟨info hr (by omega) (by omega) (by decide) (by unfold num;omega),by simp only [pt,num];omega⟩
  have c : Scan r 9 (tailD r m) (headD r) [headD r,left r m 0] (left r m 0) (right r m 0):=by
    refine ⟨rfl,_,exactEdge h.1 t.1 a.1 (by omega) (by omega) ?_,rfl,_,exactEdge a.1 h.1 f.1
      (by omega) (by omega) ?_,rfl,rfl⟩
    all_goals simp [headD,tailD,left,right,pt,west,show 0≠m by omega];omega
  have e : Scan r 9 (left r m m) (right r m m) [right r m m,tailD r m] (tailD r m) (headD r):=by
    refine ⟨rfl,_,exactEdge b.1 g.1 t.1 (by omega) (by omega) ?_,rfl,_,exactEdge t.1 b.1 h.1
      (by omega) (by omega) ?_,rfl,rfl⟩
    all_goals simp [headD,tailD,left,right,pt,west,show m≠0 by omega];omega
  exact (c.cat main).cat e

theorem periodicList {ys : List Pt} {L X : Pt} (hr : 256≤r)
    (hne : ys≠[]) (f : Scan r 9 L X ys L X) :
    ∃ w, Data r 9 w ∧ (∀ i,w (i+ys.length)=w i) ∧ (∀ i, ∀ h:i<ys.length, w (i+1)=ys[i]) := by
  have hn : 0<ys.length := List.length_pos_iff.mpr hne
  let v : Nat → Pt := fun i => ys[(i+(ys.length-1))%ys.length]'(Nat.mod_lt _ hn)
  have pv (i) : v (i+ys.length) = v i := by
    unfold v
    simp only [show i+ys.length+(ys.length-1)=i+(ys.length-1)+ys.length by omega,Nat.add_mod_right]
  have ev (i) (hi : i<ys.length) : v (i+1) = ys[i] := by
    unfold v
    simp only [show i+1+(ys.length-1)=i+ys.length by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  have l : v 0=L := by
    unfold v
    simp only [Nat.zero_add,Nat.mod_eq_of_lt (show ys.length-1<ys.length by omega)]
    exact (f.ends hn).2
  have k : v (ys.length+1)=X := by
    rw [Nat.add_comm,pv]
    exact (ev 0 hn).trans ((f.ends hn).1 hn)
  obtain ⟨_,fc,fs⟩ := f.matches v l ev k
  have all (j) : Check r 9 (v j) (v (j+1)) (v (j+2)) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases hj : j<ys.length
      · exact fc j hj
      have b := ih (j-ys.length) (by omega)
      have k0 : v j=v (j-ys.length) := by
        have e := pv (j-ys.length)
        rwa [Nat.sub_add_cancel (by omega)] at e
      have ki (i) : v (j+i)=v (j-ys.length+i) := by
        have e := pv (j-ys.length+i)
        rwa [show j-ys.length+i+ys.length=j+i by omega] at e
      rw [k0,ki 1,ki 2]
      exact b
  have good (i) : Good r 9 (v i) := by
    have t := (all (i+ys.length-1)).1
    rwa [show i+ys.length-1+1=i+ys.length by omega,pv] at t

  exact ⟨v,⟨⟨by omega,by decide⟩,by omega,by decide,good,all⟩,pv,ev⟩
end E612.Alder
