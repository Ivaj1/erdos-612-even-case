import OakString
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

abbrev Face := Option (Pt × Pt)
abbrev Ticket := Face → Int
variable {P Q : Face} {H : Ticket}

def rev : Face → Face
| none => none
| some (X,Y) => some (Y,X)
def loss (t : Int) : Face → Int
| none => 0
| some (X,Y) => 2*t-X.u-Y.u

def side (r t : Int) (X Y : Pt) (I : Node) :=
  ∃ A, Good r t A ∧ Check r t A X Y ∧ off r t (A,X) I

def port (r t : Int) : Face → Node → Prop
| none, _ => True
| some (X,Y), I => X.u+Y.u<2*t ∧ side r t X Y I ∧ ∃ J, side r t Y X J

theorem backFace (P : Face) : rev (rev P)=P := by
  cases P with
  | none => rfl
  | some a => cases a;rfl

theorem revLoss (P : Face) (t : Int) : loss t (rev P)=loss t P := by
  cases P with
  | none => rfl
  | some a => cases a;simp only [loss,rev];omega

theorem reversePort (u : port r t P I) : ∃ J, port r t (rev P) J := by
  cases P with
  | none => exact ⟨I,True.intro⟩
  | some a =>
    obtain ⟨X,Y⟩:=a
    rw [port] at u;obtain ⟨n,x,J,y⟩:=u
    exact ⟨J,by rw [rev,port];exact ⟨by omega,y,I,x⟩⟩

theorem sizePort (h : Quoin.Range r t) (u : port r t P I) :
    0≤loss t P ∧ loss t P≤2*t-2 := by
  cases P with
  | none => have :=h.ht;rw [loss];omega
  | some a =>
    obtain ⟨X,Y⟩:=a
    rw [port] at u;obtain ⟨n,⟨_,_,x,_⟩,_,_,_,y,_⟩:=u
    have :=x.1.2.2.1;have :=y.1.2.2.1;rw [loss];omega

theorem actual (u : port r t P I) (v : port r t (rev P) J) (k : 0<loss t P) :
    need r t I J (2*loss t P) := by
  cases P with
  | none => rw [loss] at k;omega
  | some a =>
    obtain ⟨X,Y⟩:=a
    rw [port] at u;rw [rev,port] at v
    obtain ⟨A,b,x,l⟩:=u.2.1;obtain ⟨B,c,y,m⟩:=v.2.1
    refine ⟨by omega,(A,X),(B,Y),⟨⟨b,c,x,y.rev⟩,?_⟩,l,m⟩
    dsimp only [loss];omega

theorem represent (n : need r t I J (2*b)) :
    ∃ P : Face, port r t P I ∧ port r t (rev P) J ∧ loss t P=b := by
  obtain ⟨u,⟨A,X⟩,⟨B,Y⟩,⟨⟨a,d,x,y⟩,e⟩,v,w⟩:=n
  dsimp only at e
  have l : side r t X Y I:=⟨A,a,x,v⟩
  have m : side r t Y X J:=⟨B,d,y.rev,w⟩
  refine ⟨some (X,Y),?_,?_,?_⟩
  · rw [port];exact ⟨by omega,l,J,m⟩
  · rw [rev,port];exact ⟨by omega,m,I,l⟩
  rw [loss];omega
end E612.Oak
