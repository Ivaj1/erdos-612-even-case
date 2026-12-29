import JuniperLoss
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
def center (j t x p : Int) := (3*j+1)*x+j*(t-p)

theorem initial (j : Int) (e : b+x+y=t*(3*r-1)+p) :
    t*(3*((3*j+1)*r)-1)+p-center j t b p-center j t x m =
      (3*j+1)*y+j*(t-2*p+m) := by unfold center;grind

theorem returnPair (j : Int) (e : b+x+y=t*(3*r-1)+p) :
    center j t x m + j*(m-q) = center j t x q ∧
    (3*j+1)*y+j*(t-2*p+m)+j*(p-m) = center j t y p := by
  unfold center;grind

def seq7 : List Pt :=
  [⟨846,1489,1⟩,⟨220,854,1⟩,⟨211,10,22⟩,⟨2,1,2⟩,⟨211,10,22⟩,⟨220,854,1⟩,⟨846,1489,1⟩]

theorem admissible : Scan 16 9 ⟨846,1489,1⟩ ⟨846,1489,1⟩ seq7 ⟨846,1489,1⟩ ⟨846,1489,1⟩ := by
  let A : Pt:=⟨846,1489,1⟩
  let B : Pt:=⟨220,854,1⟩
  let C : Pt:=⟨211,10,22⟩
  let D : Pt:=⟨2,1,2⟩
  have u : Check 16 9 A A B := by unfold Check Good Large.tax A B;dsimp only;omega
  have w : Check 16 9 A B C := by unfold Check Good Large.tax A B C;dsimp only;omega
  have m : Check 16 9 B C D := by unfold Check Good Large.tax B C D;dsimp only;omega
  have p : Check 16 9 C D C := by unfold Check Good Large.tax C D;dsimp only;omega
  exact ⟨rfl,B,u,rfl,C,w,rfl,D,m,rfl,C,p,rfl,B,m.rev,rfl,A,w.rev,rfl,A,u.rev,rfl,rfl⟩

theorem broken (v : 1≤j) :
    let y:=(3*j+1)*211+j*(9-2*1+10)
    let z:=center j 9 211 1+10-1
    0<y ∧ 0<z ∧ 2*((3*j+1)*16)*10<y+z := by
  dsimp only [center];omega

end E612.Juniper
