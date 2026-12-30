import AshHit
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range fee)
def live (r t : Int) (A X : Pt) := Good r t A ∧ ∃ Y, Check r t A X Y
def link (r t : Int) (A X B Y : Pt) :=
  ∃ Q : Pt, Q.a=A.a ∧ Q.a=B.a ∧ Check r t X Q Y ∧
    Large.tax r X Q≤Large.tax r X A ∧ Large.tax r Y Q≤Large.tax r Y B
def gap (r t : Int) (A X B Y : Pt) :=
  Good r t A ∧ Good r t B ∧ Check r t A X Y ∧ Check r t X Y B
def arm (r t : Int) (A X : Pt) (b : Int) :=
  ∃ (Y B : Pt) (xs : List Pt), xs≠[] ∧ Scan r t A X xs Y B ∧ fits r t B Y ∧ toll r t A xs B=b

theorem swap (h : link r t A X B Y) : link r t B Y A X := by
  obtain ⟨Q,a,b,c,x,y⟩:=h;exact ⟨Q,b,a,c.rev,y,x⟩

theorem opposite (h : gap r t A X B Y) : gap r t B Y A X :=
  ⟨h.2.1,h.1,h.2.2.2.rev,h.2.2.1.rev⟩

theorem on (h : gap r t A X B Y) : live r t A X := ⟨h.1,_,h.2.2.1⟩

theorem leCheck (g : Check r t A X Y) (c : V.a=A.a) (p : Large.tax r X V≤Large.tax r X A) :
    Check r t V X Y := by
  exact ⟨g.1,by rw [c];exact g.2.1,by have :=g.2.2;omega⟩

theorem below (g : fits r t V X) (c : V.a=A.a) (p : Large.tax r X V≤Large.tax r X A) :
    fits r t A X := by
  obtain ⟨P,a,h,e⟩:=g;exact ⟨P,a.trans c,h,by omega⟩

theorem choice (hr : 2≤r) (ht : t≤r) (a : live r t A X) (b : live r t B Y)
    (e : link r t A X B Y) : fits r t A X ∨ fits r t B Y := by
  obtain ⟨_,U,f⟩:=a;obtain ⟨_,V,g⟩:=b
  obtain ⟨Q,u,v,h,j,k⟩:=e
  rcases alternative hr ht (leCheck f u j).rev h (leCheck g v k) with l|l
  · exact .inl (below l u j)
  exact .inr (below l v k)

theorem chain (f : gap r t A X B Y) (p : link r t B Y L Z) (v : arm r t L Z b) :
    arm r t A X (X.u+Y.u-2*t+b) := by
  obtain ⟨Q,u,k,h,j,e⟩:=p
  obtain ⟨U,V,ys,a,c,w,rfl⟩:=v
  have g:=(leCheck f.2.2.2.rev u j).rev
  exact ⟨U,V,[X,Y]++Q::ys,by simp,⟨rfl,Y,f.2.2.1,rfl,Q,g,rfl,Z,h,update c a k e⟩,w,
    by rw [add,atom f.2.2.1 g];unfold toll;omega⟩

theorem together (p : ¬Counter r t) (h : link r t A X B Y)
    (v : arm r t A X b) (w : arm r t B Y c) : 0≤b+c := by
  obtain ⟨Q,u,k,g,j,e⟩:=h
  obtain ⟨U,V,ls,a,d,f,rfl⟩:=v
  obtain ⟨W,F,rs,l,y,z,rfl⟩:=w
  have mid : Scan r t X Q [Q] Q Y:=⟨rfl,Y,g,rfl,rfl⟩
  have n:=((back (update d a u j)).cat mid).cat (update y l k e)
  rw [List.append_assoc] at n
  change Scan r t V U (ls.reverse++Q::rs) W F at n
  by_cases pos : 0≤toll r t V (ls.reverse++Q::rs) F
  · rw [add] at pos;unfold toll at *;rw [feeBack] at pos;omega
  exact False.elim (p (reflect n (by simp) f z (by omega)))
end E612.Ash
