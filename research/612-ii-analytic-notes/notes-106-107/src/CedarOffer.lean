import CedarJoin
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}
variable {P : Price} {F : Cost} {D : Toll}

def autoPay (r t : Int) (Y : Pt) :=
  t≤Y.u ∧ t*(3*r-1)≤(2*r-1)*Y.u+2*(2*r-Y.k)

theorem auto (h : Birch.Local r t X Y Z) (q : autoPay r t Y) : Check r t X Y Z := by
  apply (Birch.testAt h).mpr
  apply Int.le_of_not_gt
  intro b
  have l:=(Birch.shortage h b).2
  have e:=h.eq;have p:=q.2
  have :=Int.mul_le_mul_of_nonneg_left (show Y.u+2≤X.u+Z.u by omega)
    (show 0≤2*r-Y.k by have :=h.gY.2.2.2.2.1;omega)
  unfold Birch.err at b;grind

def option (r t : Int) (D : Toll) (x : Int) (Y : Pt) (c : Int) :=
  c=2*bound r t ∨ ∃ X : Pt, X.a=x ∧ Good r t X ∧ Birch.Edge r X Y ∧ c=D x Y (Large.tax r Y X)

def lowest (r t : Int) (D : Toll) (W : Int → Pt → Int) :=
  ∀ x Y, option r t D x Y (W x Y) ∧ ∀ c, option r t D x Y c → W x Y≤c

theorem offers (f : Share r t F D) : ∃ W, lowest r t D W := by
  have g (x : Int) (Y : Pt) (c : Int) (h : option r t D x Y c) : 0≤c := by
    rcases h with a|⟨X,_,_,_,a⟩
    · have :=f.size 1 1;omega
    rw [a];exact (f.charge _ _ _).1
  have a (x : Int) (Y : Pt) :=
    minInt (g x Y) (show option r t D x Y (2*bound r t) from .inl rfl)
  exact ⟨fun x Y=>Classical.choose (a x Y), fun x Y=>Classical.choose_spec (a x Y)⟩

variable {W : Int → Pt → Int}

theorem optionHigh (H : Range r t) (f : Share r t F D)
    (g : Tile r t a Y b i j) (k : r<Y.k) (q : autoPay r t Y)
    (u : option r t D a Y p) (v : option r t D b Y n) :
    take r t F a Y≤p+n := by
  have s : take r t F a Y≤2*bound r t := by
    have m:=Int.mul_le_mul_of_nonneg_right q.1 (show 0≤r by have :=H.hr;omega)
    have l : r*Y.u<Y.a := by
      have :=Int.mul_le_mul_of_nonneg_right (show r≤Y.k-1 by omega)
        (show 0≤Y.u by have :=g.good.2.2.1;omega)
      have :=g.good.2.2.2.2.2.1;omega
    have :=f.size a Y.a;have :=f.size (t*(3*r-1)+Y.u-Y.a-a) Y.a
    rw [Int.mul_comm Y.u r] at m
    unfold take;omega
  rcases u with x|⟨X,rfl,h,u,rfl⟩
  · rcases v with y|⟨Z,_,_,_,y⟩
    · have :=f.size 1 1;omega
    have :=f.charge b Y (Large.tax r Y Z);omega
  rcases v with y|⟨Z,rfl,h',v,rfl⟩
  · have :=f.charge X.a Y (Large.tax r Y X);omega
  have a':=auto ⟨h,g.good,h',g.rule,u,v.rev⟩ q
  exact f.budget _ _ _ _ _ (place H a' h h') k

theorem optionLow (H : Range r t) (v : lowest r t D W)
    (h : Check r t X Y Z) (l : Face r t X Y.a (Large.tax r X Y))
    (g : Good r t Z) :
    W Y.a X≤D Y.a X (Large.tax r X Y) := by
  have j:=place H h l.good g
  have k:=capSum j.lhs l ⟨Int.le_refl _,Int.le_refl _⟩
  have u : Birch.alone r Y X := by
    have :=h.2.2;have z : 0≤Large.tax r Y Z:=by unfold Large.tax;omega
    unfold Birch.alone;omega
  have w : Birch.alone r X Y := by
    have c:=l.cap;unfold slack at c;unfold Birch.alone;omega
  exact (v Y.a X).2 _ (.inr ⟨Y,rfl,h.1,⟨k,u,w⟩,rfl⟩)

end E612.Cedar
