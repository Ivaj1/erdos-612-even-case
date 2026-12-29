import JuniperReach
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
variable {N : Threshold}
def choice (r t h : Int) (W : Cost) (a x k u : Int) :=
   u=limit r t+1 ∨ Reach r t h W a x k u

structure Minimal (r t h : Int) (W : Cost) (N : Threshold) : Prop where
  here : ∀ a x k, choice r t h W a x k (N a x k)
  least : ∀ a x k u, Reach r t h W a x k u → N a x k≤u

theorem least (H : Range r t) (h : Int) (W : Cost) : ∃ N, Minimal r t h W N := by
  have l:=span H
  have v (a x k : Int) : ∃ i, choice r t h W a x k i ∧ ∀ j, choice r t h W a x k j → i≤j := by
    apply minInt (b:=0) (c:=limit r t+1)
    · intro i j;rcases j with e|s
      · omega
      exact (levelBounds s).2
    exact .inl rfl
  let N : Threshold:=fun a x k=>Classical.choose (v a x k)
  have spec (a x k : Int) : choice r t h W a x k (N a x k) ∧
       ∀ i, choice r t h W a x k i → N a x k≤i := Classical.choose_spec (v a x k)
  exact ⟨N,fun _ _ _=>(spec _ _ _).1,fun _ _ _ i u=>(spec _ _ _).2 i (.inr u)⟩

theorem fired (m : Minimal r t h W N) (g : Triple r t a X b)
    (e : useL r t N a X k≤slack X) : Reach r t h W a X.a k (N a X.a k) ∨
      k=0 := by
  by_cases z : k=0
  · exact .inr z
  left
  rcases m.here a X.a k with j|x
  · unfold useL at e;rw [ite_eq_right z] at e
    have v:=nonneg (X:=X) (c:=limit r t-N a X.a k) g.lw
    have b1:=(needIff (c:=limit r t-N a X.a k) g.good g.lw v e).mp (Int.le_refl _)
    have f : Face r t X a (need r t X a (limit r t-N a X.a k)) :=
      ⟨g.good,g.lw,by have :=g.rw.1;have :=g.rule;omega,v,e⟩
    have :=rangeLoad f;omega
  exact x

theorem source (m : Minimal r t h W N) (g : Triple r t a X b)
    (e : useL r t N a X k≤slack X) :
    ∃ u, Reach r t h W a X.a k u ∧ ask r t a X k u=useL r t N a X k := by
  rcases fired m g e with j|x
  · exact ⟨_,j,rfl⟩
  subst k;exact ⟨0,.zero _ _,by simp [ask,useL]⟩

theorem realize (m : Minimal r t h W N) (p : Clear r t h W) : Half r t h W N := by
  refine ⟨p.base,?_,?_⟩
  · intro a X b k g l z c e
    obtain ⟨u,s,v⟩:=source m g e
    exact p.budget _ _ _ _ _ s g l (by omega)
  intro a X Y b k f g l y z c e v w
  dsimp only
  intro j
  have : 0≤Large.tax r X Y := by unfold Large.tax;omega
  obtain ⟨u,s,b1⟩:=source (k:=k) m f (by omega)
  have o:=Reach.step s f g l y c (by omega) v w j
  exact ⟨p.height _ _ _ _ o,m.least _ _ _ _ o⟩

theorem remove (H : Range r t) (z : 0≤h) :
    (∃ N, Half r t h W N) ↔ Clear r t h W := by
  constructor
  · rintro ⟨N,u⟩;exact clean u z
  intro p;obtain ⟨N,m⟩:=least H h W;exact ⟨N,realize m p⟩

theorem aggregate (H : Range r t) (q : Slim r t) (g : cover r t h) (z : 0≤h) :
    ¬Counter r t ↔ ∃ W, Beach.smooth W ∧ Clear r t h W := by
  constructor
  · intro u;obtain ⟨W,N,a,v⟩:=compress H q g z u;exact ⟨W,v.soft,clean a z⟩
  rintro ⟨W,_,p⟩
  obtain ⟨N,m⟩:=least H h W
  exact settled H q (realize m p) z

theorem onePrice (H : Range r t) (q : Slim r t) :
    ¬Counter r t ↔ ∃ W, Beach.smooth W ∧ Clear r t ((3*t+1)/2) W :=
  aggregate H q (general H q) (by have :=H.ht;omega)

theorem critical (s : 16≤r) :
    Birch.Packing r 9 ↔ ∃ W, Beach.smooth W ∧ Clear r 9 14 W := by
  rw [←Birch.pack (by omega) (by omega)]
  refine aggregate ⟨by omega,by decide⟩ ?_ (capNine s) (by decide)
  have :=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r by omega)
  unfold Slim;grind

theorem exceptional :
    Birch.Packing 12 10 ↔ ∃ W, Beach.smooth W ∧ Clear 12 10 15 W := by
  rw [←Birch.pack (by decide) (by decide)]
  exact aggregate ⟨by decide,by decide⟩ (by unfold Slim;decide) capTen (by decide)
end E612.Juniper
