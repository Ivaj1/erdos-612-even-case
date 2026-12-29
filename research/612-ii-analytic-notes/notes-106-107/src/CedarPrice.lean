import CedarRoute
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}

abbrev Price := Int → Int → Int → Int

structure Law (r t : Int) (P : Price) : Prop where
  up : ∀ a x m n : Int, m≤n → P a x m≤P a x n
  short : ∀ a x n, -bound r t≤P a x n ∧ P a x n≤0
  localFee : ∀ a X b i j, Tile r t a X b i j →
    P a X.a (limit r t-load r t X a i) - P X.a b (load r t X b j)≤X.a-t*r

theorem envelope (H : Range r t) (s : Slim r t) (p : ¬Counter r t) :
    ∃ P, Law r t P ∧ ∀ a x n c, Route r t a x n c → P a x n≤c := by
  have e (a x n : Int) : ∃ u, Route r t a x n u ∧ ∀ v, Route r t a x n v → u≤v :=
    minInt (p:=Route r t a x n) (fun _ z=>lower H s p z) .stop
  let P : Price:=fun a x n=>Classical.choose (e a x n)
  have f (a x n : Int) : Route r t a x n (P a x n) ∧ ∀ c, Route r t a x n c → P a x n≤c :=
    Classical.choose_spec (e a x n)
  refine ⟨P,⟨?_,?_,?_⟩,fun a x n=> (f a x n).2⟩
  · intro a x m n h
    exact (f a x m).2 _ ((f a x n).1.weaken h)
  · intro a x n
    exact ⟨lower H s p (f a x n).1,(f a x n).2 _ .stop⟩
  · intro a X b i j l
    have e:=(f a X.a (limit r t-load r t X a i)).2 _
      (.more l (by omega) (f X.a b (load r t X b j)).1)
    omega

structure Tariff (r t : Int) (P : Price) : Prop where
  up : ∀ a x m n : Int, m≤n → P a x m≤P a x n
  short : ∀ a x n, -bound r t≤P a x n ∧ P a x n≤bound r t
  rev : ∀ a x n, P a x n= -P x a (limit r t-n)
  ask : ∀ a X b i j, Tile r t a X b i j →
    P a X.a (limit r t-load r t X a i) +
    P b X.a (limit r t-load r t X b j)≤2*(X.a-t*r)

theorem symm {P : Price} (h : Law r t P) :
    Tariff r t (fun a x n=>P a x n-P x a (limit r t-n)) := by
  constructor
  · intro a x m n u
    have :=h.up a x m n u
    have :=h.up x a (limit r t-n) (limit r t-m) (by omega)
    omega
  · intro a x n
    have :=h.short a x n;have :=h.short x a (limit r t-n)
    omega
  · intro a x n
    rw [show limit r t-(limit r t-n)=n by omega];omega
  · intro a X b i j g
    have :=h.localFee _ _ _ _ _ g;have :=h.localFee _ _ _ _ _ g.flip
    rw [show limit r t-(limit r t-load r t X a i)=load r t X a i by omega,
      show limit r t-(limit r t-load r t X b j)=load r t X b j by omega];omega

theorem full (H : Range r t) (s : Slim r t) (p : ¬Counter r t) :
    ∃ P, Tariff r t P := by
  obtain ⟨P,g,_⟩:=envelope H s p
  exact ⟨_,symm g⟩

end E612.Cedar
