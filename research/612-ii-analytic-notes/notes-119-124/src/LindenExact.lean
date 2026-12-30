import FirSeries
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

open HalfCore (per total Checks)

def Exact (r τ k : Int) :=
  ∃ (n : Nat) (a u : HalfCore.Seq), 0<n ∧ per n a ∧ per n u ∧
    (∀ i, 1≤a i ∧ a i≤2*(τ*(3*r-1))) ∧ (∀ i, 1≤u i) ∧
    (∀ i, a i+a (i+1)+a (i+2)=τ*(3*r-1)+u (i+1)) ∧
    Checks r a u ∧ total a 0 n = τ*r*n-k

theorem turnExact {τ : Int} {L X : Pt}
    (h : Segment r τ L X L X c) (hc : c= -3) : Exact r τ 1 := by
  obtain ⟨ys,hne,f,eqn⟩ := h.realize
  have g : (ys.map Pt.a).sum=τ*r*(ys.length:Int)-1 := by have := f.sum;omega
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

theorem toCounter (a : Exact r t k) (h : 0<k) : Counter r t := by
  obtain ⟨n,A,U,b,c,d,e,f,g,w,z⟩:=a
  exact ⟨n,A,U,b,c,d,e,f,g,w,by omega⟩
end E612.Linden
