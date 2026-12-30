import AshClosureLaw
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem reject (v : Check r t A X X) (s : X.a=r*X.u) (g : r*X.u<A.a) :
    ¬ fits r t A X := by
  rintro ⟨V,c,j,h⟩
  have a : V.u=X.u:=by have :=j.2.1;have :=v.2.1;omega
  have l:=pair j (leCheck v c h)
  have :=Int.mul_lt_mul_of_pos_right g (show 0<X.u from v.1.2.2.1)
  rw [a,c,s] at l;grind

theorem shortfall (h : Quoin.Range r t)
    (g : Check r t A X X) (e : X.a=r*X.u) (j : r*X.u<A.a) (k : X.u<t)
    (m : Check r t X A Y) (a : Check r t A Y Z) (v : Check r t Y Z B)
    (b : Check r t Z B Z) (q : V.a=A.a) (d : Check r t Y V Y)
    (f : Large.tax r Y V≤Large.tax r Y A)
    (u : 2*(Y.u+Z.u-2*t)<share r t (A,Y)) :
    ¬ tests r t (initial r t) := by
  have i : safe r t (A,Y):=⟨⟨m.1,_,a⟩,V,q,d,f⟩
  have z : safe r t (B,Z):=⟨⟨b.1,_,v.rev⟩,B,rfl,b,Int.le_refl _⟩
  have s : supply r t (A,Y) (B,Z) (2*(Y.u+Z.u-2*t)):=⟨i,z,⟨m.1,b.1,a,v⟩,rfl⟩
  have o : off r t (A,X) (A,Y):=⟨reject g e j,⟨A,rfl,rfl,m,Int.le_refl _,Int.le_refl _⟩,i⟩
  have n : need r t (A,Y) (A,Y) (4*(t-X.u)) :=
    ⟨by omega,(A,X),(A,X),⟨⟨m.1,m.1,g,g.rev⟩,by dsimp;omega⟩,o,o⟩
  have y : ∃ K x, need r t (A,Y) K x:=⟨_,_,n⟩
  have eq : initial r t (A,Y)=share r t (A,Y):=by unfold initial;exact ite_eq_left y
  have nn : 0≤initial r t (B,Z) := by have :=h.ht;unfold initial share;split <;> omega
  intro p
  have :=p.2 _ _ _ _ _ _ _ (.stay i) (.stay z) s
  omega

theorem first : ¬ tests 16 9 (initial 16 9) := by
  apply shortfall (A:=⟨175,12,15⟩) (X:=⟨128,8,16⟩) (Y:=⟨132,8,17⟩)
    (Z:=⟨124,16,8⟩) (B:=⟨183,8,23⟩) (V:=⟨175,16,11⟩) ⟨by decide,by decide⟩
  all_goals simp only [Check,Good,Large.tax,share,size] <;> decide

theorem second : ¬ tests 12 10 (initial 12 10) := by
  apply shortfall (A:=⟨143,13,11⟩) (X:=⟨108,9,12⟩) (Y:=⟨112,9,13⟩)
    (Z:=⟨104,17,7⟩) (B:=⟨151,9,17⟩) (V:=⟨143,17,9⟩) ⟨by decide,by decide⟩
  all_goals simp only [Check,Good,Large.tax,share,size] <;> decide
end E612.Ash
