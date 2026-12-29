import CedarCycle
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}
abbrev Toll := Int → Pt → Int → Int
variable {P : Price} {F : Cost} {D : Toll}

def take (r t : Int) (F : Cost) (x : Int) (Y : Pt) :=
  max 0 (F x Y.a+F (t*(3*r-1)+Y.u-Y.a-x) Y.a-2*(Y.a-t*r))
structure Share (r t : Int) (F : Cost) (D : Toll) : Prop where
  rev : ∀ a x, F a x= -F x a
  size : ∀ a x, -bound r t≤F a x ∧ F a x≤bound r t
  charge : ∀ x Y i, 0≤D x Y i ∧ D x Y i≤2*bound r t
  small : ∀ x Y i, Y.k≤r → D x Y i=0
  budget : ∀ a Y b i j, Tile r t a Y b i j → r<Y.k →
    take r t F a Y≤D a Y i+D b Y j
  fund : ∀ X Y Z, Y.k≤r → Check r t X Y Z →
    Face r t X Y.a (Large.tax r X Y) → Face r t Z Y.a (Large.tax r Z Y) →
    F X.a Y.a+F Z.a Y.a+D Y.a X (Large.tax r X Y)+D Y.a Z (Large.tax r Z Y)≤2*(Y.a-t*r)

def mid (r t : Int) := 2*r*scale r t

theorem middle (r t : Int) : limit r t=mid r t+mid r t := by unfold limit mid;grind
theorem easy (g : Face r t X y i) (a : X.k≤r) : load r t X y i≤mid r t := by
  have t1:=walls g
  have e:=Int.mul_le_mul_of_nonneg_right (show 2*X.k-1≤2*r-1 by omega)
     (show 0≤scale r t by omega)
  rw [Int.sub_mul (2*r),Int.one_mul] at e
  unfold load mid;omega

def extra (r t : Int) (P : Price) (x : Int) (Y : Pt) (i : Int) :=
  if Y.k≤r then 0 else max 0 (P x Y.a (mid r t)-P x Y.a (limit r t-load r t Y x i))

theorem reserve (s : Slim r t) (f : Tariff r t P) (u : Y.k≤r)
    (g : Face r t X Y.a (Large.tax r X Y)) (h : Face r t Y X.a (Large.tax r Y X)) :
    P X.a Y.a (mid r t)+extra r t P Y.a X (Large.tax r X Y)≤
    P X.a Y.a (limit r t-load r t Y X.a (Large.tax r Y X)) := by
  have e:=easy h u;have c:=middle r t
  have w:=f.up X.a Y.a (mid r t) (limit r t-load r t Y X.a (Large.tax r Y X)) (by omega)
  unfold extra
  split
  · omega
  have k:=(compatible s g h).mpr ⟨Int.le_refl _,Int.le_refl _⟩
  have m:=f.up X.a Y.a (load r t X Y.a (Large.tax r X Y))
    (limit r t-load r t Y X.a (Large.tax r Y X)) (by omega)
  rw [f.rev Y.a X.a (mid r t), f.rev Y.a X.a (limit r t-load r t X Y.a (Large.tax r X Y)),
    show limit r t-mid r t=mid r t by omega,
    show limit r t-(limit r t-load r t X Y.a (Large.tax r X Y))=
       load r t X Y.a (Large.tax r X Y) by omega]
  omega

theorem assign (H : Range r t) (s : Slim r t) (f : Tariff r t P) :
    Share r t (fun x y=>P x y (mid r t)) (extra r t P) := by
  constructor
  · intro x y
    have :=middle r t
    rw [f.rev x y,show limit r t-mid r t=mid r t by omega]
  · exact fun x y=>f.short _ _ _
  · intro x Y i
    have :=f.short x Y.a (mid r t)
    have :=f.short x Y.a (limit r t-load r t Y x i)
    unfold extra;split <;> omega
  · intro x Y i v;unfold extra;split <;> omega
  · intro a Y b i j l k
    unfold take extra
    rw [show t*(3*r-1)+Y.u-Y.a-a=b by have :=l.rule;omega]
    have :=f.ask _ _ _ _ _ l
    simp only [ite_eq_right (show ¬Y.k≤r by omega)]
    omega
  · intro X Y Z k w l g
    have j:=place H w l.good g.good
    have :=reserve s f k l j.lhs;have :=reserve s f k g j.rhs
    have :=f.ask _ _ _ _ _ j
    omega
end E612.Cedar
