import OakJoin
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
variable {s : List Int}

theorem across (h : Range r t) (ht : t≤r) (a : Law r t) (v : Net r t A X Y B s)
    (f : Good r t A) (l : Good r t B) (w : paid r t (A,X) x) (u : safe r t (B,Y)) :
    x≤s.sum := by
  induction v generalizing x with
  | @one A X Y B i j =>
    have e:=move a w (J:=(B,Y)) (b:=X.u+Y.u-2*t) ⟨⟨f,l,i,j⟩,rfl⟩
    have :=positive a (e.1 u);simp only [List.sum_cons,List.sum_nil];omega
  | @more A X Y B V W E s i j k m ih =>
    have e:=move a w (J:=(B,Y)) (b:=X.u+Y.u-2*t) ⟨⟨f,k.1,i,j⟩,rfl⟩
    obtain ⟨_,v⟩:=front m
    have y:=turn (I:=(B,Y)) (J:=(B,V)) h ht a ⟨k.1,_,j.rev⟩ ⟨k.1,_,v⟩
      ⟨B,rfl,rfl,k,Int.le_refl _,Int.le_refl _⟩ e
    have :=ih k.1 l y u
    rw [List.sum_cons];omega

theorem sufficient (h : Range r t) (ht : t≤r) (v : Law r t) : ¬Counter r t := by
  apply (test h).mpr
  rintro n b ⟨A,X,Y,B,xs,l,_,g,⟨V,c,q,p⟩,⟨U,d,u,z⟩,rfl⟩
  have ne : xs≠[]:=by intro j;subst xs;simp at l;omega
  have j:=back (update (back (update g ne c p)) (by simpa using ne) d z)
  rw [List.reverse_reverse] at j
  obtain ⟨s,a,_,e⟩:=extract (n:=2*(n+1)) j (by omega)
  obtain ⟨_,m⟩:=front a;obtain ⟨_,k⟩:=rear a
  have i0 : safe r t (V,X):=⟨⟨q.1,_,m⟩,V,rfl,q,Int.le_refl _⟩
  have j0 : safe r t (U,Y):=⟨⟨u.1,_,k.rev⟩,U,rfl,u,Int.le_refl _⟩
  have :=across h ht v a q.1 u.1 (.inl ⟨i0,stay i0 (Int.le_refl 0)⟩) j0
  unfold toll at *;omega

theorem equivalence (h : Range r t) (ht : t≤r) :
    ¬Counter r t ↔ Law r t := ⟨necessary h,sufficient h ht⟩

theorem firstNine (hr : 16≤r) : ¬Counter r 9 ↔
    ∀ I J x z, Due r 9 I x → pool r 9 I J z → z≤15 → x≤z := by
  have h : Range r 9:=⟨by omega,by omega⟩
  exact (equivalence h (by omega)).trans (smallLaw h)

theorem inTwelve : ¬Counter 12 10 ↔
    ∀ I J x z, Due 12 10 I x → pool 12 10 I J z → z≤17 → x≤z :=
  (equivalence ⟨by decide,by decide⟩ (by decide)).trans (smallLaw ⟨by decide,by decide⟩)
end E612.Oak
