import PineBrake
namespace E612.Pine
open Large Quoin Cedar Juniper
open HalfCore (total)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt} {W : Cost} {M : Mark}

private abbrev L1 : Pt:=⟨403,14,29⟩
private abbrev H1 : Pt:=⟨31,1,31⟩
private abbrev L2 : Pt:=⟨368,15,25⟩
private abbrev H2 : Pt:=⟨417,12,35⟩
private abbrev L3 : Pt:=⟨28,2,14⟩
abbrev H3 : Pt:=⟨358,8,45⟩

private theorem firstPair : Pair 30 9 381 L1 H1 368 := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    simp only [Good,width,rest,slack,Large.tax] <;> decide
private theorem secondPair : Pair 30 9 H1.a L2 H2 28 := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    simp only [Good,width,rest,slack,Large.tax] <;> decide
private theorem lastPair : Pair 30 9 H2.a L3 H3 423 := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    simp only [Good,width,rest,slack,Large.tax] <;> decide

theorem carry (a : W 381 403=8) (b : W 31 368=113)
    (c : W 417 28= -132) (d : W 358 423=22) :
    send 30 9 W (send 30 9 W (issue 30 9 W)) ⟨358,8,45⟩ 423 2 1 := by
  have i : issue 30 9 W H1 368 (rest 30 L1 H1) 1 :=
    ⟨381,L1,firstPair,rfl,by simp [rise,L1,H1,a,b],by decide⟩
  have j : send 30 9 W (issue 30 9 W) H2 28 (rest 30 L2 H2) 1 :=
    ⟨H1,L2,_,_,i,secondPair,by decide,by decide,rfl,by simp [rise,L2,H1,H2,b,c],by decide⟩
  exact ⟨H2,L3,_,_,j,lastPair,by decide,by decide,by decide,
    by simp [rise,L3,H2,H3,c,d],by decide⟩

theorem thirdHeight (p : X.a=423) (g : Triple 30 9 358 X y)
    (h : Large.tax 30 H3 X≤2) : 29≤X.u ∧ 49≤y := by
  simp only [Large.tax,H3] at h
  have :=g.rule
  omega
end E612.Pine
