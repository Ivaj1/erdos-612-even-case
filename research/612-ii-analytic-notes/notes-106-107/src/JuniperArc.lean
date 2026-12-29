import CedarFlat
import BeachPrice
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
theorem big (f : Face r t X x i) (h : r<X.k) : mid r t<load r t X x i := by
  have :=walls f
  have v:=Int.mul_le_mul_of_nonneg_right (show 2*r+1≤2*X.k-1 by omega)
     (show 0≤scale r t by omega)
  rw [Int.add_mul,Int.one_mul] at v
  unfold load mid;omega

theorem small (f : Face r t X x i) (h : load r t X x i≤mid r t) : X.k≤r :=
  Int.le_of_not_gt fun e => by have :=big f e;omega

inductive End (r t : Int) (W : Cost) : Int → Int → Int → Int → Prop where
| stop {a x n : Int} (e : n≤mid r t) : End r t W a x n (W a x)
| next {a : Int} {X : Pt} {b i j n c : Int} (s : Tile r t a X b i j)
    (l : n+load r t X a i≤limit r t)
    (u : End r t W X.a b (load r t X b j) c) :
    End r t W a X.a n (X.a-t*r+c)

theorem weaken (s : End r t W a x n c) (h : m≤n) : End r t W a x m c := by
  cases s with
  | stop e => exact .stop (by omega)
  | next f l u => exact .next f (by omega) u

def Reads (r t : Int) (W : Cost) (a x n c : Int) :=
  ∃ (X Z : Pt) (i : Int) (B : Pt) (xs : List Pt), X.a=x ∧ width r t a ∧ side r t Z ∧
    width r t B.a ∧ xs≠[] ∧ Face r t X a i ∧ n+load r t X a i≤limit r t ∧
    Large.tax r X (liftPt r t (fill a a) X)≤i ∧
    (∀ L : Pt, L.a=a → Large.tax r X L≤i → Scan r t L X xs Z (liftPt r t B Z)) ∧
    fee r t xs+W Z.a B.a=c

theorem read (H : Range r t) (q : Slim r t) (s : End r t W a x n c) :
    n≤mid r t ∧ c=W a x ∨ Reads r t W a x n c := by
  induction s with
  | stop b => exact .inl ⟨b,rfl⟩
  | @next a X b i j n c f l u ih =>
    right
    rcases ih with ⟨b0,t0⟩|⟨Y,Z,k,B,xs,e,_,z,g,v,h,y,_,r1,a1⟩
    · refine ⟨X,X,i,fill b b,[X],rfl,f.lw,⟨f.good,small f.rhs b0⟩,f.rw,by simp,
        f.lhs,l,f.pad H,?_,?_⟩
      · intro A a0 s0
        subst a
        have h : Check r t A X (liftPt r t (fill b b) X) :=
          Tile.read (B:=liftPt r t (fill b b) X) f s0 (f.flip.pad H)
        exact ⟨rfl,_,h,rfl,rfl⟩
      · simp [fee,t0,fill]
    subst b
    have p:= (compatible q f.rhs h).mp y
    refine ⟨X,Z,i,B,X::xs,rfl,f.lw,z,g,by simp,f.lhs,l,f.pad H,?_,?_⟩
    · intro A a0 s0
      subst a
      exact ⟨rfl,Y,f.read s0 p.1,r1 X rfl p.2⟩
    · unfold fee at *
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
      grind

theorem floorMid (H : Range r t) (q : Slim r t) (f : fits r t W)
    (s : End r t W a x (mid r t) c) : W a x≤c := by
  rcases read H q s with ⟨_,v⟩|⟨X,Z,i,B,xs,rfl,b,z,g,v,h,y,d,f1,a1⟩
  · omega
  have :=middle r t
  have l:=small h (by omega)
  have u : arc r t a X.a Z.a B.a (fee r t xs) :=
    ⟨b,g,liftPt r t (fill a a) X,X,Z,liftPt r t B Z,xs,rfl,rfl,rfl,rfl,⟨h.good,l⟩,z,v,f1 _ rfl d,rfl⟩
  have :=f _ _ _ _ _ u;omega

end E612.Juniper
