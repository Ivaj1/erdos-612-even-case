import BoxSeven
namespace E612.Boxes
open Large
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

def triple (x p : Int) : Pt := ⟨x,p,(x-1)/p+1⟩
abbrev Tags := List (Int × Int × Int)

def writeArc (r : Int) : Tags → Int → Int → List Pt
  | [],_,_ => []
  | (p,q,w)::ts,x,L =>
    triple x p :: triple (30*r-10+p-x-L) q :: triple (L+q-p) w ::
      writeArc r ts (x+w-q) (L+q-p)

def piece (r x : Int) (k : Nat) (ts : Tags) : List Pt :=
  triple 5 1 :: writeArc r (ts++List.replicate k (1,15,15)) x 5

def here (r : Int) (L X R : Pt) : Bool :=
  decide (1≤X.a ∧ X.a≤2*(10*(3*r-1)) ∧ 1≤X.u ∧ 1≤X.k ∧ X.k≤2*r ∧
    (X.k-1)*X.u < X.a ∧ X.a≤X.k*X.u ∧
    L.a+X.a+R.a=10*(3*r-1)+X.u ∧ X.a+tax r X L+tax r X R≤X.k*X.u)

def loop (r : Int) (Z A : Pt) : Pt → List Pt → Bool
  | _,[] => false
  | L,[X] => here r L X A && decide (X.a=Z.a ∧ X.u=Z.u ∧ X.k=Z.k)
  | L,X::Y::ys => here r L X Y && loop r Z A X (Y::ys)

theorem atSite {r L X R} (e : here r L X R=true) : Check r 10 L X R := by
  unfold here at e
  obtain ⟨a,b,c,d,f,g,h,i,j⟩ := of_decide_eq_true e
  exact ⟨⟨a,b,c,d,f,g,h⟩,i,j⟩

theorem ofLoop {r Z A L X ys} (e : loop r Z A L (X::ys)=true) :
    Scan r 10 L X (X::ys) Z A := by
  induction ys generalizing L X with
  | nil =>
    simp only [loop,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [Scan]
    refine ⟨rfl,A,atSite e.1,?_⟩
    obtain ⟨i,j,k⟩ := e.2
    rw [Scan];cases X;cases Z;simp_all
  | cons y ys ih =>
    simp only [loop,Bool.and_eq_true] at e
    rw [Scan];exact ⟨rfl,y,atSite e.1,ih e.2⟩

def direct (r z : Int) (ys : List Pt) : Bool :=
  let Z := triple z 15
  match ys with
  | [] => false
  | X::xs => loop r Z X Z (X::xs) && decide ((ys.map Pt.a).sum=10*r*(ys.length:Int)-1)

theorem model {r z ys} (e : direct r z ys=true) : Counter r 10 := by
  apply Failure.counter
  cases ys with
  | nil => contradiction
  | cons x xs =>
    simp only [direct,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨triple z 15,x,x::xs,by simp,ofLoop e.1,by omega⟩
end E612.Boxes
