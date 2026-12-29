import CedarTile
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}

inductive Route (r t : Int) : Int → Int → Int → Int → Prop where
| stop {a x n : Int} : Route r t a x n 0
| more {a : Int} {X : Pt} {b i j n c : Int} (s : Tile r t a X b i j)
    (l : n+load r t X a i≤limit r t)
    (u : Route r t X.a b (load r t X b j) c) :
    Route r t a X.a n (X.a-t*r+c)

theorem Route.weaken (s : Route r t a x n c) (h : m≤n) : Route r t a x m c := by
  cases s with
  | stop => exact .stop
  | more f v u => exact .more f (by omega) u

def Reads (r t a x n c : Int) :=
  ∃ (X Z : Pt) (b i : Int) (B : Pt) (xs : List Pt), X.a=x ∧ width r t a ∧ Good r t Z ∧ Good r t B ∧
    Face r t X a i ∧ n+load r t X a i≤limit r t ∧
    Large.tax r X (liftPt r t (fill a a) X)≤i ∧
    (∀ L : Pt, L.a=a → Large.tax r X L≤i → Scan r t L X xs Z (liftPt r t B Z)) ∧
    fee r t xs=c ∧ B.a=b

theorem chain (H : Range r t) (q : Slim r t) (s : Route r t a x n c) :
    c=0 ∨ Reads r t a x n c := by
  induction s with
  | stop => exact .inl rfl
  | @more a X b i j n c f l u ih =>
    right
    rcases ih with t0|⟨Y,Z,w,k,B,xs,e,_,z,g,h,y,_,r1,a1,d⟩
    · refine ⟨X,X,b,i,fill b b,[X],rfl,f.lw,f.good,(one H f.rw (by omega)).1,
        f.lhs,l,f.pad H,?_,?_,rfl⟩
      · intro A a0 s0
        subst a
        have h : Check r t A X (liftPt r t (fill b b) X) :=
          Tile.read (B:=liftPt r t (fill b b) X) f s0 (f.flip.pad H)
        exact ⟨rfl,_,h,rfl,rfl⟩
      · simp [fee,t0]
    subst b
    have p:= (compatible q f.rhs h).mp y
    refine ⟨X,Z,w,i,B,X::xs,rfl,f.lw,z,g,f.lhs,l,f.pad H,?_,?_,d⟩
    · intro A a0 s0
      subst a
      exact ⟨rfl,Y,f.read s0 p.1,r1 X rfl p.2⟩
    · unfold fee at *
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
      grind

def bound (r t : Int) := 8*(t*(3*r-1))+2+2*ceilT r t

theorem lower (H : Range r t) (q : Slim r t) (p : ¬Counter r t)
    (s : Route r t a x n c) : -bound r t≤c := by
  have e:=canonical H (j:=0) (by decide) (by have :=degree H;omega)
  have v:=e.pos;have :=degree H
  unfold bound
  rcases chain H q s with g|⟨X,Z,b,i,B,xs,_,wa,z,g,h,l,f,u,b1,_⟩
  · omega
  by_cases s0 : c≤ -(2*ceilT r t)-8*(t*(3*r-1))-2
  · obtain ⟨b0,j1,j2⟩:=closeArc H (one H wa (by omega)).1 h.good g z
      (u _ rfl f) (b:=2*ceilT r t) (by omega)
    have j3:=(universal H).mp p _ _ _ _ _ j1
    have :=H.ht;unfold refund at j3;omega
  omega

end E612.Cedar
