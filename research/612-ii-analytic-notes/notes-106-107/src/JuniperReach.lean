import JuniperLift
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
variable {N : Threshold}
def ask (r t a : Int) (X : Pt) (k u : Int) :=
  if k=0 then 0 else need r t X a (limit r t-u)

inductive Reach (r t h : Int) (W : Cost) : Int → Int → Int → Int → Prop where
| zero (a x : Int) : Reach r t h W a x 0 0
| step {a : Int} {X Y : Pt} {b k u : Int} (s : Reach r t h W a X.a k u)
     (f : Triple r t a X Y.a) (g : Triple r t X.a Y b) (l : X.k≤r) (m : r<Y.k)
     (c : k≤h) (e : ask r t a X k u+Large.tax r X Y≤slack X)
     (v : 0≤rest r X Y) (w : Y.k=2*r → b≤rest r X Y)
     (p : 0<k+gain r t W a X.a Y.a+gain r t W X.a Y.a b) :
     Reach r t h W Y.a b (k+gain r t W a X.a Y.a+gain r t W X.a Y.a b)
       (load r t Y b (rest r X Y))

structure Clear (r t h : Int) (W : Cost) : Prop where
  base : fence r t W
  height : ∀ a x k u, Reach r t h W a x k u → k≤h
  budget : ∀ a X b k u, Reach r t h W a X.a k u →
    Triple r t a X b → X.k≤r → ask r t a X k u≤slack X → k+gain r t W a X.a b≤0

theorem takeTile (g : Triple r t X.a Y b) (v : 0≤rest r X Y)
    (w : Y.k=2*r → b≤rest r X Y) : Tile r t X.a Y b (Large.tax r Y X) (rest r X Y) := by
  refine ⟨g.good,g.lw,g.rw,g.rule,by unfold Large.tax;omega,v,by unfold rest;omega,?_,w⟩
  intro i;unfold Large.tax;rw [i,Int.sub_self,Int.zero_mul];omega

theorem levelBounds (s : Reach r t h W a x k u) : 0≤k ∧ 0≤u := by
  cases s with
  | zero => exact ⟨by decide,by decide⟩
  | step l f g s m c e v w p =>
    exact ⟨Int.le_of_lt p,(rangeLoad (takeTile g v w).rhs).1⟩

theorem allowed (g : Triple r t a X b) (e : k=0 ∨ N a X.a k≤u)
    (s : ask r t a X k u≤slack X) : useL r t N a X k≤ask r t a X k u := by
  by_cases v : k=0
  · simp [useL,ask,v]
  have y:=e.resolve_left v
  unfold useL ask at *
  rw [ite_eq_right v] at s ⊢
  simp only [ite_eq_right v]
  have l:=nonneg (X:=X) (c:=limit r t-u) g.lw
  have b1:=(needIff (c:=limit r t-u) g.good g.lw l s).mp (Int.le_refl _)
  exact (needIff g.good g.lw l s).mpr ⟨b1.1,by omega⟩

theorem reached (T : Half r t h W N) (z : 0≤h)
    (s : Reach r t h W a x k u) : k≤h ∧ (k=0 ∨ N a x k≤u) := by
  induction s with
  | zero => exact ⟨z,.inl rfl⟩
  | @step a X Y b k u s f g l m c e v w p ih =>
    have o : 0≤Large.tax r X Y:=by unfold Large.tax;omega
    have a1:=allowed f ih.2 (by omega)
    have x:=T.pair _ _ _ _ _ f g l m (levelBounds s).1 c (by omega) v w
    dsimp only at x
    exact ⟨(x p).1,.inr (x p).2⟩

theorem clean (T : Half r t h W N) (z : 0≤h) : Clear r t h W := by
  refine ⟨T.base,fun _ _ _ _ s=>(reached T z s).1,?_⟩
  intro a X b k u s f l e
  have c:=reached T z s
  have :=allowed f c.2 e
  exact T.low _ _ _ _ f l (levelBounds s).1 c.1 (by omega)
end E612.Juniper
