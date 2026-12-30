import AshBridge
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range one width degree fill seat)
def extra (t : Int) (A : Pt) := max 0 (3*t-2*A.a)
def cap (r t : Int) (A : Pt) := A.a+t*(3*r-1)+extra t A-2*(t*r)
theorem capOk (h : Range r t) (a : Good r t A) : 0≤cap r t A := by
  have e:=Int.mul_le_mul_of_nonneg_left h.hr (show 0≤t by have :=h.ht;omega)
  have j:=a.1
  have u : t*(3*r-1)=3*(t*r)-t:=by grind
  have :=h.ht;unfold cap extra;omega

theorem pave (h : Range r t) (a : Good r t A) (x : Good r t X) :
    ∃ P V : Pt, V.a=A.a ∧ Large.tax r X V≤Large.tax r X A ∧
      fits r t P V ∧ Check r t P V X ∧ P.a+A.a-2*(t*r)=cap r t A := by
  let d:=t*(3*r-1)
  let f:=extra t A
  have r0:=h.hr;have t0:=h.ht;have a0:=a.1;have u:=x.1
  have z : 5*t≤d := by
    have := Int.mul_le_mul_of_nonneg_left (show 5≤3*r-1 by omega) (show 0≤t by omega)
    unfold d;omega
  have g : 0≤f ∧ f≤3*t ∧ 3*t≤2*A.a+f := by unfold f extra;omega
  have s : d+f≤(2*r-1)*(2*A.a+f) := by
    have :=Int.mul_le_mul_of_nonneg_left g.2.2 (show 0≤2*r-1 by omega)
    have :=Int.mul_le_mul_of_nonneg_left h.hr (show 0≤t by omega)
    unfold d;grind
  let V:=fill A.a (A.a+X.a+f)
  have v : Good r t V:=(one h (show width r t A.a from ⟨a0,a.2.1⟩)
    (show A.a≤A.a+X.a+f by omega)).1
  let P : Pt:=⟨d+f,2*A.a+f,num (d+f) (2*A.a+f)⟩
  have i : Good r t P ∧ P.k<2*r := seat h (show width r t (d+f) by change 1≤d+f ∧ d+f≤2*d;omega)
    (by omega) s
  have k : P.k+V.k≤2*r := by have :=i.2;change P.k+1≤2*r;omega
  refine ⟨P,V,rfl,?_,⟨_,rfl,exactEdge i.1 v v k k ?_,Int.le_refl _⟩,⟨v,?_,?_⟩,by simp only [P,d,f,cap];omega⟩
  · by_cases j : X.k=2*r
    · simp [Large.tax,j,V,fill]
    have :=Int.mul_le_mul_of_nonneg_right (show 1≤2*r-X.k by have :=x.2.2.2.2.1;omega)
      (show 0≤A.a+X.a+f by omega)
    rw [Int.one_mul] at this
    simp only [Large.tax,V,fill];omega
  · simp only [P,V,fill,d];omega
  · simp only [P,V,fill,d];omega
  rw [Good.zero i.1 (by omega)]
  have z1:=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤X.u by have :=x.2.2.1;omega)
  simp only [V,fill,Large.tax,Int.one_mul];omega

theorem cover (h : Range r t) (p : ¬ Counter r t) (f : live r t A X)
    (c : arm r t A X b) : -cap r t A≤b := by
  obtain ⟨a,_,u⟩:=f
  obtain ⟨P,V,e,l,d,g,k⟩:=pave h a u.1
  obtain ⟨Y,B,xs,ne,v,t0,rfl⟩:=c
  have j : Scan r t P V (V::xs) Y B:= ⟨rfl,X,g,update v ne e l⟩
  have z : 0≤toll r t P (V::xs) B :=
    Int.le_of_not_gt (fun y=>p (reflect j (by simp) d t0 y))
  change 0≤toll r t P ([]++V::xs) B at z
  rw [add] at z
  unfold toll at *
  have :=show Quoin.fee r t []=0 by simp [Quoin.fee]
  omega

theorem terminal (h : Range r t) (g : gap r t A X B Y) :
    arm r t A X (X.u+Y.u-2*t+cap r t B) := by
  obtain ⟨P,V,e,l,d,k,j⟩:=pave h g.2.1 g.2.2.2.1
  have y:=(leCheck g.2.2.2.rev e l).rev
  refine ⟨V,P,[X,Y]++V::[],by simp,⟨rfl,Y,g.2.2.1,rfl,V,y,rfl,P,k.rev,rfl,rfl⟩,d,?_⟩
  rw [add,atom g.2.2.1 y];simp [toll,Quoin.fee];omega
end E612.Ash
