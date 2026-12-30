import AshDemand
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range minInt)
variable {I J K M : Node} {Lw H : Fund}

def residual (r t : Int) (I : Node) (u : Int) :=
  limit r t I u ∨ ∃ J y z, Load r t J y ∧ pool r t I J z ∧ u=z-y

structure Bounds (r t : Int) (Lw H : Fund) : Prop where
  lo : ∀ I, Load r t I (Lw I)
  high : ∀ I x, Load r t I x → x≤Lw I
  hi : ∀ I, residual r t I (H I)
  low : ∀ I x, residual r t I x → H I≤x
  between : ∀ I, 0≤Lw I ∧ Lw I≤H I ∧ H I≤2*t-2

theorem envelope (h : Range r t) (p : Clear r t) : ∃ Lw H, Bounds r t Lw H := by
  have a (I : Node) : ∃ z, Load r t I z ∧ ∀ x, Load r t I x → x≤z := by
    let pred (x : Int):= Load r t I (-x)
    have u (x : Int) (v : pred x) : 2-2*t≤x := by
      have :=bounded h (show Load r t I (-x) from v);omega
    obtain ⟨z,y,g⟩:=minInt u (show pred 0 from .zero)
    refine ⟨-z,y,?_⟩
    intro k e;have :=g (-k) (by unfold pred;rw [Int.neg_neg];exact e);omega
  have b (I : Node) : ∃ z, leastVal (residual r t I) z := by
    refine minInt (b:=0) ?_ (show residual r t I (2*t-2) from .inl (.inl rfl))
    rintro k (v|⟨J,y,z,u,f,d⟩)
    · exact p.1 _ _ _ .zero v
    have :=p.2 I J _ _ z .zero u f;omega
  let X (I : Node) := Classical.choose (a I)
  let Y (I : Node) := Classical.choose (b I)
  have f (I : Node) : Load r t I (X I) ∧ ∀ x, Load r t I x → x≤X I :=
    Classical.choose_spec (a I)
  have g (I : Node) : leastVal (residual r t I) (Y I) := Classical.choose_spec (b I)
  refine ⟨X,Y,fun I=>(f I).1,fun I=>(f I).2,fun I=>(g I).1,fun I=>(g I).2,?_⟩
  intro I
  refine ⟨(f I).2 _ .zero,?_,(g I).2 _ (.inl (.inl rfl))⟩
  rcases (g I).1 with v|⟨J,y,z,u,e,d⟩
  · exact p.1 _ _ _ (f I).1 v
  have :=p.2 I J _ _ z (f I).1 u e;omega

theorem applied (a : Bounds r t Lw H) (n : need r t I J (2*b)) : b≤Lw I+H J := by
  have f:=a.between J;have g:=a.between I
  by_cases e : b≤H J
  · omega
  rcases a.hi J with v|⟨K,y,z,u,w,d⟩
  · have :=a.high I _ (.one n v (by omega) (by omega));omega
  have :=a.high I _ (.more n w u (by omega) (by omega));omega

theorem midpoint (a : Bounds r t Lw H) : Routing r t (fun I=>Lw I+H I) := by
  constructor
  · intro I _;have :=a.between I;omega
  · intro I z;have :=a.low I 0 (.inl (.inr (.inl ⟨rfl,z⟩)));have :=a.between I;omega
  · intro I J b g;obtain ⟨k,rfl⟩:=half g
    have :=applied a g;have :=applied a (exchange g);omega
  · intro I J b g;obtain ⟨k,rfl⟩:=even g
    have :=a.low I _ (.inl (.inr (.inr ⟨J,k,g,rfl⟩)));have :=a.between I;omega
  intro I J K M b c d h k l
  obtain ⟨u,rfl⟩:=even h;obtain ⟨v,rfl⟩:=even k
  have d0:=l.2.2.2
  let z:=K.2.u+M.2.u-2*t
  have f : pool r t I J (u+v+z):=⟨K,M,u,v,z,h,k,by rw [d0] at l;exact l,rfl⟩
  have :=a.low I _ (.inr ⟨J,_,_,a.lo J,f,rfl⟩)
  have :=a.low J _ (.inr ⟨I,_,_,a.lo I,flip f,rfl⟩)
  dsimp only [z] at *;omega

theorem transport (h : Range r t) (ht : t≤r) : ¬Counter r t ↔ Clear r t := by
  refine ⟨clear h,?_⟩
  intro v;obtain ⟨Lw,H,a⟩:=envelope h v;exact (globalRule h ht).2 ⟨_,midpoint a⟩
end E612.Ash
