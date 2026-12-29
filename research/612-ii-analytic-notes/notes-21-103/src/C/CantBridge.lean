import CantLeg
import QuoinClose
namespace E612.Cant
open Large Pairing Oblique Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Price} {v M : Int}

def viable (r : Int) (P : Price) :=
  pays r P ∨ ∀ L x z R b, Quoin.arc r 9 L x z R b → P L x-P z R≤1000000*b

theorem dualFull (pay : viable r P) (hr : 120≤r) (a0 : 1≤L) (b0 : 1≤R)
    (l : X.a+L≤8*r+2) (f : Z.a+R≤8*r+2)
    (x0 : Good r 9 X) (z0 : Good r 9 Z) (x1 : X.k≤r) (z1 : Z.k≤r)
    (step : Segment r 9 (rim r L X.a) X Z (rim r R Z.a) s)
    (e : 3*c=s+(X.a-L)+(Z.a-R)) :
    P L X.a-P Z.a R≤1000000*c ∧ P R Z.a-P X.a L≤1000000*c := by
  rcases pay with g|g
  · exact dual g hr a0 b0 l f x0 z0 (by omega) (by omega) step e
  have w : Quoin.width r 9 L:=⟨a0,by have :=x0.1;omega⟩
  have v : Quoin.width r 9 R:=⟨b0,by have :=z0.1;omega⟩
  constructor
  · obtain ⟨p,h,j,y⟩:=step.realize
    refine g L X.a Z.a R c ⟨w,v,_,_,_,_,p,rfl,rfl,rfl,rfl,⟨x0,x1⟩,⟨z0,z1⟩,h,j,?_⟩
    have :=j.sum;unfold Quoin.fee;simp only [rim] at this;omega
  · obtain ⟨p,h,j,y⟩:=step.rev.realize
    refine g R Z.a X.a L c ⟨v,w,_,_,_,_,p,rfl,rfl,rfl,rfl,⟨z0,z1⟩,⟨x0,x1⟩,h,j,?_⟩
    have :=j.sum;unfold Quoin.fee;simp only [rim] at this;omega

theorem allEdges (s : Quoin.fits r 9 P) : viable r (fun L x=>1000000*P L x) := by
  right;intro L x z R b a
  have :=s _ _ _ _ _ a;dsimp;omega
end E612.Cant
