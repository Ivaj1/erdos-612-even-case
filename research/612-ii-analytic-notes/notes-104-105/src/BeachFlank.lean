import BeachShort
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}

variable {D E F : Pt}
def flank (r t L x : Int) (s : List Pt) (C X : Pt) :=
  width r t L ∧ Good r t C ∧
  ((s=[] ∧ C.a=L ∧ X.a=x) ∨
    (s≠[] ∧ ∃ A J, A.a=L ∧ J.a=x ∧ side r t J ∧ Scan r t A J s C X))

theorem rejoin (e : X.a=H.a) (f : Good r t H) (j : C.k+H.k≤2*r)
    (s : Scan r t A J xs C X) (n : xs≠[]) : Scan r t A J xs C H := by
  induction xs generalizing A J with
  | nil => contradiction
  | cons i xs ih =>
    rw [Scan] at s;obtain ⟨rfl,N,u,v⟩:=s
    by_cases k : xs=[]
    · subst xs;rw [Scan] at v;obtain ⟨rfl,rfl⟩:=v
      have q : Check r t A J H :=by
        refine ⟨u.1,by have :=u.2.1;omega,?_⟩
        rw [Good.zero f j];have :=u.2.2;unfold Large.tax at *;omega
      exact ⟨rfl,_,q,rfl,rfl⟩
    exact ⟨rfl,N,u,ih v k⟩

theorem adjust (s : flank r t L x xs C X) (e : X.a=H.a)
    (f : Good r t H) (j : C.k+H.k≤2*r) : flank r t L x xs C H := by
  obtain ⟨l,o,b|⟨n,A,J,a,y,p,g⟩⟩:=s
  · exact ⟨l,o,.inl ⟨b.1,b.2.1,by have :=b.2.2;omega⟩⟩
  exact ⟨l,o,.inr ⟨n,A,J,a,y,p,rejoin e f j g n⟩⟩

theorem attach (s : flank r t L x xs C X)
    (p : side r t X) (z : side r t Z) (g : width r t B.a)
    (e : ys≠[]) (m : Scan r t C X ys Z B) :
    ∃ A J, A.a=L ∧ J.a=x ∧ openArc r t A J (xs++ys) Z B := by
  obtain ⟨l,o,⟨rfl,b,h⟩|⟨n,A,J,a,y,q,f⟩⟩:=s
  · exact ⟨C,X,b,h,by rw [b];exact l,g,p,z,e,m⟩
  exact ⟨A,J,a,y,by rw [a];exact l,g,q,z,by simp [n],f.cat m⟩

theorem twist (h : openArc r t A X xs Z B) : openArc r t B Z xs.reverse X A := by
  obtain ⟨l,f,x,z,n,s⟩:=h
  exact ⟨f,l,z,x,by simp [n],reverseScan s⟩
theorem turnFee : fee r t xs.reverse=fee r t xs := by simp [fee,List.sum_reverse]

theorem zero (r t L x : Int) : cross r t L x L x≤0 :=by unfold cross hop;omega
end E612.Beach
