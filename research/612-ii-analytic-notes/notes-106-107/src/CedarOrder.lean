import CedarTie
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}

def scale (r t : Int) := 2*(t*(3*r-1))+2
def limit (r t : Int) := 4*r*scale r t
def load (r t : Int) (X : Pt) (y i : Int) :=
  (2*X.k-1)*scale r t+value r t X y i

theorem walls (h : Face r t X y i) :
    -scale r t<value r t X y i ∧ value r t X y i<scale r t := by
  obtain ⟨a,p,q,_⟩:=debris h.good
  have :=h.good.2.1
  unfold scale value shift
  repeat' first | split | omega

theorem combined (r t : Int) (X Y : Pt) (i j : Int) :
    load r t X Y.a i+load r t Y X.a j-limit r t =
    2*(X.k+Y.k-2*r-1)*scale r t + (value r t X Y.a i+value r t Y X.a j) := by
  unfold load limit;grind

theorem compatible (s : Slim r t) (h : Face r t X Y.a i) (g : Face r t Y X.a j) :
    load r t X Y.a i+load r t Y X.a j≤limit r t ↔ accepts r X Y i j := by
  have v:=walls h;have w:=walls g
  have z:=combined r t X Y i j
  by_cases b : X.k+Y.k≤2*r
  · have l:=Int.mul_le_mul_of_nonneg_right
      (show 2*(X.k+Y.k-2*r-1)≤ -2 by omega) (show 0≤scale r t by omega)
    have c : accepts r X Y i j := by
      have :=h.pos;have :=g.pos
      unfold accepts
      rw [Good.zero g.good b,Good.zero h.good (by omega)]
      omega
    constructor
    · intro; exact c
    · intro; rw [Int.neg_mul] at l;omega
  by_cases f : X.k+Y.k=2*r+1
  · rw [←ties s h g f]
    rw [show 2*(X.k+Y.k-2*r-1)=0 by omega,Int.zero_mul] at z;omega
  have l:=Int.mul_le_mul_of_nonneg_right
    (show 2≤2*(X.k+Y.k-2*r-1) by omega) (show 0≤scale r t by omega)
  have c : ¬accepts r X Y i j:=by intro a;have :=capSum h g a;omega
  constructor
  · intro a;exfalso;omega
  · intro a;exact False.elim (c a)

theorem exchange (s : Slim r t) {i' j' : Int}
    (h : Face r t X Y.a i) (g : Face r t Y X.a j)
    (h' : Face r t U Y.a i') (g' : Face r t V X.a j')
    (l : X.a=U.a) (e : Y.a=V.a)
    (a : accepts r X Y i j) (b : accepts r U V i' j') :
    accepts r X V i j' ∨ accepts r U Y i' j := by
  have h₂ : Face r t X V.a i:=by rwa [←e]
  have g₂ : Face r t Y U.a j:=by rwa [←l]
  have h₃ : Face r t U V.a i':=by rwa [←e]
  have g₃ : Face r t V U.a j':=by rwa [←l]
  rw [←compatible s h g] at a
  rw [←compatible s h₃ g₃,←l,←e] at b
  rw [←compatible s h₂ g',←compatible s h' g₂,←l,←e]
  omega

end E612.Cedar
