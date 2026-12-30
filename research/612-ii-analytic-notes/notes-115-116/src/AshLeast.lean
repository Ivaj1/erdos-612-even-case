import AshNet
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
variable {s e l' : List Int}
def Bad (r t : Int) (s : List Int) :=
  ∃ A X Y B, Net r t A X Y B s ∧ fits r t A X ∧ fits r t B Y ∧ s.sum < 0

def Least (r t : Int) (s : List Int) :=
  Bad r t s ∧ ∀ e : List Int, e.length<s.length → ¬ Bad r t e

theorem beginBad (h : Range r t) (g : Counter r t) : ∃ s, Bad r t s := by
  obtain ⟨n,b,⟨A,X,Y,B,xs,l,d,f,a,v,u⟩,w⟩:=sixes h g
  obtain ⟨s,p,_,c⟩:=extract (n:=2*(n+1)) f (by omega)
  exact ⟨s,A,X,Y,B,p,a,v,by omega⟩

theorem finishBad (g : Bad r t s) : Counter r t := by
  obtain ⟨A,X,Y,B,p,a,v,c⟩:=g
  obtain ⟨xs,l,h,u⟩:=scan p
  exact reflect h (by intro j;rw [j] at l;simp at l;omega) a v (by omega)

theorem least (g : ∃ s, Bad r t s) : ∃ s, Least r t s := by
  obtain ⟨s,h⟩:=g
  suffices ∀ n : Nat, ∀ p : List Int, Bad r t p → p.length≤n → ∃ s, Least r t s from
    this s.length s h (by omega)
  intro n
  induction n with
  | zero =>
    intro p a u;exact ⟨p,a,fun e v=>by omega⟩
  | succ n ih =>
    intro p a u
    by_cases e : ∃ l : List Int, l.length<p.length ∧ Bad r t l
    · obtain ⟨l,f,k⟩:=e
      exact ih l k (by omega)
    exact ⟨p,a,fun l j g=>e ⟨l,j,g⟩⟩

theorem crossing (hr : 2≤r) (ht : t≤r) (a : Least r t (s++e))
    (v : Net r t A X L Y s) (w : Net r t Y R Z B e) (p : Check r t L Y R)
    (u : fits r t A X) (z : fits r t B Z) :
    (fits r t Y L ∧ ¬fits r t Y R ∧ 0≤s.sum ∧ e.sum≤(s++e).sum) ∨
    (fits r t Y R ∧ ¬fits r t Y L ∧ 0≤e.sum ∧ s.sum≤(s++e).sum) := by
  obtain ⟨_,_,_,_,_,_,_,b⟩:=a.1
  have f:=neq v; have g:=neq w
  have lh : fits r t Y L → 0≤s.sum := by
    intro h
    exact Int.le_of_not_gt (fun i=>a.2 s (by simp;exact List.length_pos_iff.mpr g) ⟨_,_,_,_,v,u,h,i⟩)
  have rh : fits r t Y R → 0≤e.sum := by
    intro h
    exact Int.le_of_not_gt (fun i=>a.2 e (by simp;exact List.length_pos_iff.mpr f) ⟨_,_,_,_,w,h,z,i⟩)
  obtain ⟨_,k⟩:=rear v
  obtain ⟨_,j⟩:=front w
  rw [List.sum_append] at b ⊢
  rcases alternative hr ht k p j with l|l
  · exact .inl ⟨l,fun h=>by have :=lh l;have :=rh h;omega,lh l,by have :=lh l;omega⟩
  exact .inr ⟨l,fun h=>by have :=rh l;have :=lh h;omega,rh l,by have :=rh l;omega⟩

theorem threshold (hr : 2≤r) (ht : t≤r) (a : Least r t (s++e)) :
    0≤s.sum ∨ s.sum≤(s++e).sum := by
  by_cases f : s=[]
  · simp [f]
  by_cases g : e=[]
  · simp [g]
  obtain ⟨_,_,_,_,j,u,z,b⟩:=a.1
  obtain ⟨_,_,_,v,p,w⟩:=split j f g
  rcases crossing hr ht a v w p u z with h|h
  · exact .inl h.2.2.1
  exact .inr h.2.2.2
end E612.Ash
