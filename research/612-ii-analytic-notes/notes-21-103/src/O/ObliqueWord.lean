import AscentMix
import LargeCounter
import PairArc
namespace E612.Oblique
open Large Pairing Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

theorem aroundScan (hr : 16≤r) {ys : List Pt} (hne : ys≠[]) (f : Scan r 9 A X ys A X) :
    ∃ (v : Nat → Pt), let a:=fun i=>(v i).a
                      let u:=fun i=>(v i).u
                      Word r a u ∧ (∀ i, a i≤2*(27*r-9)) ∧ per ys.length a ∧ per ys.length u ∧
                      v 0=A ∧ v 1=X ∧ ∀ i, ∀ e : i<ys.length, v (i+1)=ys[i] := by
  have hn : 0<ys.length := List.length_pos_iff.mpr hne
  let v : Nat → Pt := fun i => ys[(i+(ys.length-1))%ys.length]'(Nat.mod_lt _ hn)
  have pv (i) : v (i+ys.length) = v i := by
    unfold v
    simp only [show i+ys.length+(ys.length-1)=i+(ys.length-1)+ys.length by omega,Nat.add_mod_right]
  have ev (i) (hi : i<ys.length) : v (i+1) = ys[i] := by
    unfold v
    simp only [show i+1+(ys.length-1)=i+ys.length by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  have l : v 0=A := by
    unfold v
    simp only [Nat.zero_add,Nat.mod_eq_of_lt (show ys.length-1<ys.length by omega)]
    exact (f.ends hn).2
  have k : v (ys.length+1)=X := by
    rw [Nat.add_comm,pv]
    exact (ev 0 hn).trans ((f.ends hn).1 hn)
  obtain ⟨st,fc,fs⟩ := f.matches v l ev k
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
  have pa : per ys.length (fun i => (v i).a) := fun i => congrArg Pt.a (pv i)

  refine ⟨v,?_,fun i=>by change (v i).a≤_;have :=(good i).2.1;omega,pa,fun j=>congrArg Pt.u (pv j),l,st,ev⟩
  refine ⟨hr,fun i=>(good i).1,fun i=>(good _).2.2.1,?_,?_⟩
  · intro j
    have :=(all j).2.1;omega
  · intro j
    have e:=(all j).1
    exact ⟨_,⟨e.2.2.2.1,e.2.2.2.2.2.1,e.2.2.2.2.2.2⟩,e.2.2.2.2.1,(all j).2.2⟩

def feasible (r d b c : Int) :=
  ∃ (n m : Nat) (a u : HalfCore.Seq), 0<m ∧ m≤n ∧ Word r a u ∧ per n a ∧ per n u ∧
    (∀ i, a i≤2*(27*r-9)) ∧ small r a 0 ∧ small r a m ∧
    D a 0=d ∧ D a m=b ∧ Excursion.E r a 0 m=c

theorem embed (hr : 120≤r) (g : Segment r 9 A X Z B s) (h : Segment r 9 Z B A X t)
    (l : X.a+A.a≤8*r+2) (f : B.a+Z.a≤8*r+2)
    (e : 3*c=s+(X.a-A.a)+(Z.a-B.a)) :
    feasible r (X.a-A.a) (B.a-Z.a) c := by
  obtain ⟨xs,nx,fx,sx⟩:=g.realize
  obtain ⟨ys,ny,fy,_⟩:=h.realize
  have x : 0<xs.length:=List.length_pos_iff.mpr nx
  have y : 0<ys.length:=List.length_pos_iff.mpr ny
  obtain ⟨v,p,a1,pa,pu,v0,v1,ae⟩:=aroundScan (by omega) (by simp [nx]) (fx.cat fy)
  have ex (i) (hi : i<xs.length) : v (i+1)=xs[i] := by
    rw [ae i (by simp;omega),List.getElem_append_left]
  have z : v xs.length=Z := by
    have :=ex (xs.length-1) (by omega)
    rw [Nat.sub_add_cancel x,(fx.ends x).2] at this
    exact this
  have b : v (xs.length+1)=B := by
    rw [ae _ (by simp;omega),List.getElem_append_right (by omega)]
    simpa using (fy.ends y).1 y
  have w:=(fx.matches v v0 ex b).2.2
  have j:=fx.sum
  refine ⟨(xs++ys).length,xs.length,_,_,x,by simp,p,pa,pu,a1,?_,?_,?_,?_,?_⟩
  · simp only [small,S,Nat.zero_add,v0,v1];omega
  · simp only [small,S,z,b];omega
  · simp [D,v1,v0]
  · simp [D,z,b]
  · unfold Excursion.E;rw [w];grind

def permitted (r : Int) (P : Int → Int) :=
  ∀ d b c, feasible r d b c → P d-P b≤c

end E612.Oblique
