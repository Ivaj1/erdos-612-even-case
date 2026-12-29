import CedarBank
import BirchPack
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}

variable {P : Price} {F : Cost} {D : Toll}

variable {v : Nat → Pt}

def flow (F : Cost) (D : Toll) (r : Int) (X Y : Pt) :=
  F X.a Y.a+D Y.a X (Large.tax r X Y)-D X.a Y (Large.tax r Y X)

theorem move (H : Range r t) (s : Share r t F D) (l : Good r t A) (g : Good r t B)
    (f : Check r t A X Y) (h : Check r t X Y Z) (k : Check r t Y Z B) :
    flow F D r X Y-flow F D r Y Z≤2*(Y.a-t*r) := by
  have z:=s.rev Z.a Y.a
  unfold flow
  by_cases a : Y.k≤r
  · have :=s.fund X Y Z a h (place H f l h.1).rhs (place H k h.1 g).lhs
    rw [s.small _ Y _ a,s.small _ Y _ a]
    omega
  have x:=nextLow h.rev f.rev (by omega)
  have w:=nextLow h k (by omega)
  rw [s.small _ X _ x,s.small _ Z _ w]
  have v:=s.budget _ _ _ _ _ (place H h f.1 k.1) (by omega)
  unfold take at v
  rw [show t*(3*r-1)+Y.u-Y.a-X.a=Z.a by have :=h.2.1;omega] at v
  omega

theorem passage (H : Range r t) (s : Share r t F D) (h : line r t v)
    (g : ∀ i, Good r t (v i)) (i n : Nat) :
    flow F D r (v (i+1)) (v (i+2))-flow F D r (v (i+n+1)) (v (i+n+2))≤
    2*(total (fun j=>(v j).a) (i+2) n-t*r*(n:Int)) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    have z:=move H s (g i) (g _) (h i) (h (i+1)) (h (i+2))
    have l:=ih (i+1)
    rw [total,Int.natCast_succ,Int.mul_add,Int.mul_one]
    rw [show i+1+n=i+(n+1) by omega,show i+1+1=i+2 by omega] at l
    rw [show i+2+1=i+1+2 by omega]
    omega

theorem paid (H : Range r t) (s : Share r t F D) : ¬Counter r t := by
  intro e
  have b : 0≤bound r t := by have :=s.size 1 1;omega
  obtain ⟨u,n,h,g,l⟩:=fromWord e (b:=3*bound r t+1) (by omega)
  have c:=passage H s h g 0 n
  have p (X Y : Pt) : -3*bound r t≤flow F D r X Y ∧ flow F D r X Y≤3*bound r t := by
    have :=s.size X.a Y.a
    have :=s.charge Y.a X (Large.tax r X Y);have :=s.charge X.a Y (Large.tax r Y X)
    unfold flow;omega
  have :=p (u 1) (u 2);have :=p (u (0+n+1)) (u (0+n+2))
  simp only [Nat.zero_add] at *
  omega

theorem sharing (H : Range r t) (s : Slim r t) :
    ¬Counter r t ↔ ∃ F D, Share r t F D := by
  constructor
  · intro h
    obtain ⟨P,u⟩:=full H s h
    exact ⟨_,_,assign H s u⟩
  rintro ⟨F,D,k⟩;exact paid H k

theorem dual (H : Range r t) (s : Slim r t) (hr : 3≤r) (ht : t≤r+2) :
    Birch.Packing r t ↔ ∃ F D, Share r t F D := by
  rw [←Birch.pack hr ht,sharing H s]

theorem nine (hr : 16≤r) :
    Birch.Packing r 9 ↔ ∃ F D, Share r 9 F D := by
  apply dual ⟨by omega,by decide⟩ _ (by omega) (by omega)
  have :=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r by omega)
  unfold Slim;grind

theorem twelve : Birch.Packing 12 10 ↔ ∃ F D, Share 12 10 F D :=
  dual ⟨by decide,by decide⟩ (by unfold Slim;decide) (by decide) (by decide)
end E612.Cedar
