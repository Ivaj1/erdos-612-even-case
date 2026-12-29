import LargeScan
import HalfCore

namespace E612.Large
open HalfCore (per total Checks)
set_option maxHeartbeats 1000000

theorem Scan.ends {r τ L X Z R ys} (h : Scan r τ L X ys Z R) (hn : 0<ys.length) :
    (∀ h₁ : 0<ys.length, ys[0]=X) ∧ ys[ys.length-1]=Z := by
  induction ys generalizing L X with
  | nil => simp at hn
  | cons y ys ih =>
    rw [Scan] at h
    obtain ⟨rfl,A,_,f⟩ := h
    refine ⟨fun _ => rfl,?_⟩
    cases ys with
    | nil => exact f.1
    | cons z zs =>
      have g := (ih f (by simp)).2
      simpa using g

theorem shift (v : Nat → Int) (i n : Nat) :
    total (fun i => v (i+1)) i n = total v (i+1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [total,total,ih]

theorem Scan.matches {r τ L X Z R ys} (h : Scan r τ L X ys Z R)
    (v : Nat → Pt) (l : v 0=L) (e : ∀ i, ∀ hi : i<ys.length, v (i+1)=ys[i])
    (g : v (ys.length+1)=R) :
    v 1=X ∧ (∀ j, j<ys.length → Check r τ (v j) (v (j+1)) (v (j+2))) ∧
    total (fun i => (v i).a) 1 ys.length = (ys.map Pt.a).sum := by
  induction ys generalizing L X v with
  | nil =>
    rw [Scan] at h
    exact ⟨g.trans h.2.symm,by simp,by simp [total]⟩
  | cons y ys ih =>
    rw [Scan] at h
    obtain ⟨rfl,A,hc,hs⟩ := h
    have fx : v 1=X := e 0 (by simp)
    obtain ⟨fa,fe,fd⟩ := ih hs (fun i => v (i+1)) fx (fun i hi => e (i+1) (by simpa)) g
    refine ⟨fx,?_,?_⟩
    · intro j hj
      cases j with
      | zero => rw [l,fx,show v 2=A from fa]; exact hc
      | succ j => exact fe j (by simpa using hj)
    · rw [List.length_cons,total,List.map_cons,List.sum_cons,fx]
      rw [←shift (fun i => (v i).a) 1 ys.length]
      exact congrArg (X.a+·) fd

def Counter (r τ : Int) :=
  ∃ (n : Nat) (a u : HalfCore.Seq), 0<n ∧ per n a ∧ per n u ∧
    (∀ i, 1≤a i ∧ a i≤2*(τ*(3*r-1))) ∧ (∀ i, 1≤u i) ∧
    (∀ i, a i+a (i+1)+a (i+2)=τ*(3*r-1)+u (i+1)) ∧
    Checks r a u ∧ total a 0 n < τ*r*n

theorem Failure.counter {r τ} (h : Failure r τ) : Counter r τ := by
  obtain ⟨L,X,ys,hne,f,g⟩ := h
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
  have all (j) : Check r τ (v j) (v (j+1)) (v (j+2)) := by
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
  have good (i) : Good r τ (v i) := by
    have t := (all (i+ys.length-1)).1
    rwa [show i+ys.length-1+1=i+ys.length by omega,pv] at t
  have pa : per ys.length (fun i => (v i).a) := fun i => congrArg Pt.a (pv i)
  refine ⟨ys.length,(fun i => (v i).a),(fun i => (v i).u),hn,pa,
    fun i => congrArg Pt.u (pv i),fun i => ⟨(good i).1,(good i).2.1⟩,
    fun i => (good i).2.2.1,?_,?_,?_⟩
  · intro i
    have e := (all i).2.1
    
    exact e
  · intro i
    have e := (all i).1
    exact ⟨_,e.2.2.2.2.2.1,e.2.2.2.2.2.2,e.2.2.2.2.1,(all i).2.2⟩
  · rw [HalfCore.around pa 1] at fs
    rw [fs]
    exact g


end E612.Large
