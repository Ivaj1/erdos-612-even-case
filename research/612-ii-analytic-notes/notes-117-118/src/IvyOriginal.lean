import IvyExtract
namespace E612.Ivy
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q v h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin
variable {a u : HalfCore.Seq}

def Height (a : HalfCore.Seq) (r t U0 : Int) (i : Nat) :=
  3*U0*(total a 1 i-t*r*(i:Int))

theorem difference (a : HalfCore.Seq) (r t U0 : Int) (i : Nat) :
    Height a r t U0 (i+1)=Height a r t U0 i+3*U0*(a (i+1)-t*r) := by
  unfold Height;rw [HalfCore.join a 1 i 1]
  simp only [total,Int.add_zero,Nat.add_comm 1 i,Int.natCast_add,Int.natCast_one]
  grind

structure Input (r t : Int) (n : Nat) (a u : HalfCore.Seq) : Prop where
  len : 0<n
  width : per n a
  delta : per n u
  size : ∀ i, 1≤a i ∧ a i≤2*(t*(3*r-1))
  pos : ∀ i, 1≤u i
  rule : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1)
  contacts : Checks r a u

theorem inputWalk (f0 : Design r t Q M D0 U0 V0 W0) (g0 : Input r t n a u) :
    ∃ w : Nat → Pt, (∀ i, (w i).a=a i) ∧ Walk r t Q M D0 U0 V0 W0 w (Height a r t U0) := by
  obtain ⟨k,ha,hu,size,pos,g,ct⟩:=g0
  have f (i : Nat) : ∃ c, HalfCore.Contact r (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) c := ct i
  let c (i : Nat) := Classical.choose (f i)
  have hc (i : Nat) : HalfCore.Contact r (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (c i) := Classical.choose_spec (f i)
  let v (i : Nat) : Pt := ⟨a i,u i,c (i+n-1)⟩
  have good (j : Nat) : Good r t (v j) := by
    have e:=hc (j+n-1)
    rw [show j+n-1+1=j+n by omega,ha,hu] at e
    unfold HalfCore.Contact at e
    have lo : 1≤c (j+n-1) := by
      by_cases l : c (j+n-1)≤0
      · have d := Int.mul_nonneg (show 0≤-c (j+n-1) by omega) (show 0≤u j by have :=pos j;omega)
        rw [Int.neg_mul] at d
        have :=size j;omega
      omega
    exact ⟨(size j).1,(size j).2,pos j,lo,e.2.2.1,e.1,e.2.1⟩
  have w : line r t v := by
    intro i
    refine ⟨good _,g i,?_⟩
    have e:=hc (i+n)
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,ha,ha,ha,hu,hu,hu] at e
    simp only [Large.tax,v,show i+1+n-1=i+n by omega]
    exact e.2.2.2

  exact ⟨v,fun i=>rfl,⟨f0,good,w,fun i=>difference _ _ _ _ i⟩⟩

theorem roll (h : per n a) (i k : Nat) :
    Height a r t U0 (i+n*k)=Height a r t U0 i+
      k*(3*U0*(total a 0 n-t*r*n)) := by
  unfold Height
  rw [HalfCore.join,HalfCore.laps h]
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

theorem regular (x : per n a) (e : ∀ i, (w i).a=a i) (i k : Nat) :
    worth w M V0 W0 (i+n*k)=worth w M V0 W0 i := by
  unfold worth
  rw [show i+n*k+1=i+1+n*k by omega,e,e,e,e,periodMul x,periodMul x]
end E612.Ivy
