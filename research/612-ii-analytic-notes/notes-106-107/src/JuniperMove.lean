import JuniperRank
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
variable {N : Threshold} {f : Nat → Pt}
def level (r t : Int) (N : Threshold) (X Y : Pt) (k : Int) :=
    N X.a Y.a k≤load r t X Y.a (Large.tax r X Y)

theorem localMove (T : Test r t h W N) (v : Tile r t a X b i j) (u : -h≤k)
    (e : k≤h) (z : N a X.a k ≤ limit r t-load r t X a i) :
    N X.a b (k+gain r t W a X.a b) ≤ load r t X b j := by
  have l : Triple r t a X b:=⟨v.good,v.lw,v.rw,v.rule⟩
  have y:=T.localStep _ _ _ _ l u e
  apply Int.le_of_not_gt
  intro d
  exact (Int.not_le_of_gt y) ((splitBudget l).mpr ⟨i,j,v,by omega,by omega⟩)

theorem move (H : Range r t) (s : Slim r t) (T : Test r t h W N) (z : 0≤h)
    (l : Good r t A) (u : Good r t Z) (v : Check r t A X Y) (w : Check r t X Y Z)
    (p : -h≤k) (e : k≤h) (y : level r t N X Y k) :
    ∃ j, -h≤j ∧ j≤h ∧ level r t N Y Z j ∧ W X.a Y.a+k-(W Y.a Z.a+j)≤Y.a-t*r := by
  have f:=place H v l w.1;have g:=place H w v.1 u
  have a:=(compatible s f.rhs g.lhs).mpr ⟨Int.le_refl _,Int.le_refl _⟩
  have m:=localMove T g p e (by unfold level at y;omega)
  have b:=rangeLoad g.rhs
  let j:=k+gain r t W X.a Y.a Z.a
  have r1 : W X.a Y.a+k-(W Y.a Z.a+j)=Y.a-t*r := by unfold j gain;omega
  have r2 : j≤h := by
    by_cases c : h<j
    · have :=T.stop Y.a Z.a j c;unfold j at *;omega
    omega
  by_cases t0 : -h≤j
  · exact ⟨j,t0,r2,m,by omega⟩
  exact ⟨-h,Int.le_refl _,by omega,by unfold level;rw [T.start _ _ _ (Int.le_refl _)];omega,by omega⟩

def cut (W : Cost) (f : Nat → Pt) (i : Nat) := W (f (i+1)).a (f (i+2)).a

theorem travel (H : Range r t) (s : Slim r t) (T : Test r t h W N) (z : 0≤h)
    (w : line r t f) (g : ∀ i, Good r t (f i)) (i n : Nat)
    (p : -h≤k) (e : k≤h) (y : level r t N (f (i+1)) (f (i+2)) k) :
    ∃ j, -h≤j ∧ j≤h ∧ level r t N (f (i+n+1)) (f (i+n+2)) j ∧
       cut W f i+k-(cut W f (i+n)+j)≤total (fun a=>(f a).a) (i+2) n-t*r*(n:Int) := by
  induction n generalizing i k with
  | zero => exact ⟨k,p,e,y,by simp [total]⟩
  | succ n ih =>
    obtain ⟨d,u,v,b,c⟩:=move H s T z (g i) (g _) (w i) (w (i+1)) p e y
    have eq : cut W f i+k-(cut W f (i+1)+d)≤(f (i+2)).a-t*r:=c
    obtain ⟨j,p1,p2,m,o⟩:=ih (i+1) u v b
    rw [show i+1+n=i+(n+1) by omega] at m o
    refine ⟨j,p1,p2,m,?_⟩
    rw [total,Int.natCast_succ,Int.mul_add,Int.mul_one]
    rw [show i+2+1=i+1+2 by omega]
    omega

theorem paid (H : Range r t) (s : Slim r t) (T : Test r t h W N) (z : 0≤h)
    (w0 : fence r t W) : ¬Counter r t := by
  intro e
  have :=degree H
  obtain ⟨f,n,w,g,l⟩:=fromWord e (b:=4*(t*(3*r-1))+2*h+1) (by omega)
  have c:=rangeLoad (place H (w 0) (g 0) (g 2)).rhs
  have v : level r t N (f 1) (f 2) (-h) := by
    unfold level;rw [T.start _ _ _ (Int.le_refl _)];exact c.1
  obtain ⟨j,p,q,_,o⟩:=travel H s T z w g 0 n (Int.le_refl _) (by omega) v
  have bound (i : Nat) : -2*(t*(3*r-1))≤cut W f i ∧ cut W f i≤2*(t*(3*r-1)) :=
    w0 _ _ ⟨(g _).1,(g _).2.1⟩ ⟨(g _).1,(g _).2.1⟩
  have :=bound 0;have :=bound (0+n)
  change cut W f 0+ (-h)-(cut W f (0+n)+j)≤total (fun a=>(f a).a) 2 n-t*r*(n:Int) at o
  omega
end E612.Juniper
