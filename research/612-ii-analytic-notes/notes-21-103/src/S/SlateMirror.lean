import SlateSix
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def hand (x z b : Int) (n : Nat) := node x ∧ node z ∧
  ∃ (X Z : Pt) (s : List Pt), X.a=x ∧ Z.a=z ∧ endOk X ∧ endOk Z ∧
    Scan 12 10 H X s Z H ∧ s.length=n ∧ fee s-115=b

def reflect (x : Int) := if x=173 then 173 else 332-x
def toll (x : Int) := if x=173 then (0:Int) else 5
theorem reflected (a : node x) : node (reflect x) ∧ reflect (reflect x)=x ∧ toll (reflect x)=toll x := by
  unfold node reflect toll at *;split
  · simp;omega
  · split <;> omega

theorem turning (s : Scan 12 10 L X xs Z R) : Scan 12 10 R Z xs.reverse X L := by
  induction xs generalizing L X with
  | nil => simp only [Scan,List.reverse_nil] at *;exact ⟨s.2.symm,s.1.symm⟩
  | cons Y xs ih =>
    rw [Scan] at s
    obtain ⟨rfl,U,f,g⟩:=s
    rw [List.reverse_cons]
    exact (ih g).cat (ys:=[X]) ⟨rfl,L,f.rev,rfl,rfl⟩

theorem revHand (u : hand x z b n) : hand z x b n := by
  obtain ⟨a,d,X,Z,s,q,w,i,m,p,rfl,rfl⟩:=u
  refine ⟨d,a,Z,X,_,w,q,m,i,turning p,by simp,?_⟩
  simp [fee]

def peg (x : Int) : Pt := ⟨x,15,if x≤180 then 12 else 13⟩
theorem strong (a : 174≤x) (b : x≤186) : endOk (peg x) := by
  unfold endOk Good;simp only [peg];split <;> omega

theorem inner (a : 174≤x) (b : x≤186) (c : x+y=360) :
    Check 12 10 H (peg x) (peg y) := by
  have t:=strong a b
  refine ⟨t.1,by simp only [peg,H];omega,?_⟩
  simp only [Large.tax,peg,H];split <;> omega

theorem asWay (h : hand x z b n) : way x (reflect z) (b+toll z) := by
  obtain ⟨a,d,X,Z,s,q,w,i,m,p,rfl,rfl⟩:=h
  have l:=(reflected d).1
  by_cases f : z=173
  · rw [f] at w ⊢;simp only [reflect,toll,↓reduceIte,Int.add_zero]
    exact ⟨_,a,by unfold node;omega,X,Z,_,q,w,i,m,p,rfl,rfl⟩
  unfold node at d
  have e:=strong (x:=346-z) (by omega) (by omega)
  have g:=strong (x:=z+14) (by omega) (by omega)
  have t : Scan 12 10 Z H [H,peg (346-z),peg (z+14)] (peg (z+14)) H :=
    ⟨rfl,_,crossing m e (by simp only [peg];omega),
     rfl,_,inner (by omega) (by omega) (by omega),
     rfl,_,(inner (by omega) (by omega) (by omega)).rev,rfl,rfl⟩
  refine ⟨_,a,l,X,_,_,q,?_,i,g,p.cat t,rfl,?_⟩
  · simp only [peg,reflect,ite_eq_right f];omega
  · rw [crossSum]
    simp [fee,peg,toll,f];omega
end E612.Slate
