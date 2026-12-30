import AshShare
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
variable {I J K M : Node} {G : Fund}

def limit (r t : Int) (I : Node) (x : Int) :=
  x=2*t-2 ∨ (x=0 ∧ ¬∃ J b, need r t I J b) ∨
  ∃ J b, Trail r t I J (2*b) ∧ x=b+cap r t J.1
def pool (r t : Int) (I J : Node) (x : Int) :=
  ∃ K M b c d, Trail r t I K (2*b) ∧ Trail r t J M (2*c) ∧ supply r t K M (2*d) ∧ x=b+c+d

theorem flip (a : pool r t I J x) : pool r t J I x := by
  obtain ⟨K,M,b,c,d,h,k,⟨l,m,z,u⟩,y⟩:=a
  exact ⟨M,K,c,b,d,k,h,⟨m,l,opposite z,by omega⟩,by omega⟩
theorem even (v : Trail r t I J b) : ∃ k, b=2*k := by
  induction v with
  | stay => exact ⟨0,rfl⟩
  | @next B C m n _ a ih =>
    obtain ⟨k,rfl⟩:=ih
    obtain ⟨_,L,⟨_,j⟩,_⟩:=a
    exact ⟨k+(B.2.u+L.2.u-2*t),by omega⟩
theorem half (a : need r t I J b) : ∃ k, b=2*k := by
  obtain ⟨_,K,M,⟨_,e⟩,_⟩:=a
  exact ⟨2*t-K.2.u-M.2.u,by omega⟩

inductive Load (r t : Int) : Node → Int → Prop where
| zero {I : Node} : Load r t I 0
| one {I J : Node} {b z : Int} : need r t I J (2*b) → limit r t J z → 0≤z → z<b →
    Load r t I (b-z)
| more {I J K : Node} {b z y : Int} : need r t I J (2*b) → pool r t J K z →
    Load r t K y → y≤z → z-y<b → Load r t I (b-z+y)

def Clear (r t : Int) :=
  (∀ I x z, Load r t I x → limit r t I z → x≤z) ∧
  ∀ I J x y z, Load r t I x → Load r t J y → pool r t I J z → x+y≤z

theorem bounded (h : Range r t) (j : Load r t I x) : 0≤x ∧ x≤2*t-2 := by
  cases j with
  | zero => have :=h.ht;omega
  | one v _ _ _ => have :=needOk v;omega
  | more v _ _ _ _ => have :=needOk v;omega

theorem upper (h : Range r t) (v : Routing r t G) (a : limit r t I z) : G I≤2*z := by
  rcases a with e|⟨e,n⟩|⟨J,b,y,e⟩
  · by_cases f : ∃ J b, need r t I J b
    · obtain ⟨J,b,n⟩:=f;have :=v.seed _ (needOk n).2.2.1;omega
    have :=v.zero I f
    have :=h.ht;omega
  · have :=v.zero I n;omega
  have :=v.endcap _ _ _ y;omega

theorem shareMax (v : Routing r t G) (a : pool r t I J z) : G I+G J≤2*z := by
  obtain ⟨K,M,b,c,d,h,k,l,y⟩:=a
  have :=v.jointly _ _ _ _ _ _ _ h k l;omega

theorem compelled (h : Range r t) (v : Routing r t G) (a : Load r t I x) : 2*x≤G I := by
  induction a with
  | @zero I =>
    by_cases f : ∃ J b, need r t I J b
    · obtain ⟨J,b,n⟩:=f;have :=v.seed _ (needOk n).2.2.1;omega
    have :=v.zero I f;omega
  | one n y _ _ =>
    have :=v.charge _ _ _ n;have :=upper h v y;omega
  | more n y _ _ _ ih =>
    have :=v.charge _ _ _ n;have :=shareMax v y;omega

theorem clear (h : Range r t) (p : ¬Counter r t) : Clear r t := by
  obtain ⟨G,v⟩:=seed h p
  constructor
  · intro I x z j k
    have :=compelled h v j;have :=upper h v k;omega
  intro I J x y z i j k
  have :=compelled h v i;have :=compelled h v j;have :=shareMax v k;omega
end E612.Ash
