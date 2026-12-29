import SpruceSites
namespace E612.Spruce
open HalfCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r d t M p q h f g s z k D X B A E J : Int} {a u v w : Seq} {i j n : Nat}

theorem point (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    {Z : Seq} (f : ∀ j,0≤Z j ∧ Z j≤k) (i : Nat) :
    score v Z (i+2) ≤ k*hole v (i+2)+
      Z (i+2)*first v i-Z (i+4)*first v (i+2) := by
  have pm:=small v i
  have pn:=small v (i+2)
  have a1:=f (i+2);have a2:=f (i+4)
  have z : last v i+first v (i+2)≤cash v (i+4) := by
    have e:=spare c b i;unfold rest at e;omega
  have h:=Int.mul_le_mul_of_nonneg_left z (show 0≤max (Z (i+2)) (Z (i+4)) by omega)
  have p:=Int.mul_le_mul_of_nonneg_right (show Z (i+2)≤max (Z (i+2)) (Z (i+4)) by omega)
    pm.2.2.1
  have q:=Int.mul_le_mul_of_nonneg_right (show Z (i+4)≤max (Z (i+2)) (Z (i+4)) by omega)
    pn.2.2.2.2.1
  have r1:=Int.mul_le_mul_of_nonneg_right a1.2 pn.2.2.2.2.2.1
  have e1 : need v (i+2+1)=hole v (i+2)+first v i+last v i := by
    unfold hole first;omega
  unfold score
  rw [show i+2+2=i+4 by omega,e1,Int.mul_add,Int.mul_add]
  rw [Int.mul_add] at h
  omega

theorem addBound {x y z : Seq} (m : ∀ i,x i≤k*y i+z i-z (i+2)) (i j : Nat) :
    total x i j≤k*total y i j+total z i j-total z (i+2) j := by
  induction j generalizing i with
  | zero => simp [total]
  | succ j ih =>
    have h:=ih (i+1)
    rw [show i+1+2=i+2+1 by omega] at h
    rw [total,total,total,total,Int.mul_add]
    have :=m i;omega

theorem twoShift (v : Seq) (i n : Nat) :
    total (fun j=>v (j+2)) i n=total v (i+2) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [total,total,ih,show i+2+1=i+1+2 by omega]

theorem dual (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    {Z : Seq} (f : ∀ j,0≤Z j ∧ Z j≤k) (z : per n Z) :
    total (score v Z) 0 n≤k*total (hole v) 0 n := by
  let F : Seq :=fun i=>Z (i+2)*first v i
  have p : per n F := by
    intro i; unfold F first last send due need cash
    have pv : ∀ j,v (j+n)=v j:=b.pv
    have pz : ∀ j,Z (j+n)=Z j:=z
    simp only [Nat.add_assoc,Nat.reduceAdd]
    simp only [show ∀ j,i+(n+j)=i+j+n from fun j=>by omega,pv,pz]
  have s : per n (score v Z) := by
    intro i;unfold score cash need
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,z,z,b.pv,b.pv]
  have h:=addBound (x:=fun i=>score v Z (i+2)) (y:=fun i=>hole v (i+2)) (z:=F)
    (k:=k) (fun i=>by
       simp only [F,show i+2+2=i+4 by omega]
       exact point c b f i) 0 n
  rw [twoShift,twoShift,around s,around (periodic b.pv).1,around p (0+2)] at h
  omega

theorem optimal (c : Briar.Field r d M n a u w) (b : Law r a u v n) :
    per n (pick v) ∧ (∀ i,0≤pick v i ∧ pick v i≤1) ∧
    total (score v (pick v)) 0 n=total (hole v) 0 n := by
  have z : per n (pick v):=by intro i;unfold pick;rw [(periodic b.pv).1]
  refine ⟨z,by intro i;unfold pick;split <;> omega,?_⟩
  let f : Seq :=fun i=>pick v i*cash v i
  have p : per n f := by intro i;unfold f cash;rw [z,b.pv]
  have m:=dual c b (k:=1) (Z:=pick v) (by intro i;unfold pick;split <;> omega) z
  rw [Int.one_mul] at m
  have e:=addBound (x:=hole v) (y:=score v (pick v)) (z:=fun i=> -f i) (k:=1)
    (fun i=>by rw [Int.one_mul,selected c b];unfold f;omega) 0 n
  have pn : per n (fun i=> -f i) := by intro i;dsimp only;rw [p]
  rw [around pn (0+2),Int.one_mul] at e
  omega

end E612.Spruce
