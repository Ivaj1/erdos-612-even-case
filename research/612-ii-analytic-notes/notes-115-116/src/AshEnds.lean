import AshLoops
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin
def mirror (r t : Int) (A : Pt) :=
  let d:=t*(3*r-1)
  let u:=d+2*A.a
  (⟨2*d,u,num (2*d) u⟩ : Pt)

theorem pad (h : Range r t) (a : Good r t A) (x : Good r t X) :
    fits r t (mirror r t A) (liftPt r t A X) ∧
    Check r t (mirror r t A) (liftPt r t A X) X := by
  have d:=degree h
  have j:=h.hr;have v:=a.1;have w:=x.1
  have k:=(one h (show width r t A.a from ⟨v,a.2.1⟩) (show A.a≤t*(3*r-1)+A.a+X.a by omega)).1
  change Good r t (liftPt r t A X) at k
  have u:=Int.mul_le_mul_of_nonneg_right (show 2≤2*r-1 by omega)
    (show 0≤t*(3*r-1)+2*A.a by omega)
  have i:=seat h (x:=2*(t*(3*r-1))) (y:=t*(3*r-1)+2*A.a) ⟨by omega,by omega⟩
      (by omega) (by omega)
  change Good r t (mirror r t A) ∧ (mirror r t A).k<2*r at i
  have f : (mirror r t A).k+(liftPt r t A X).k≤2*r:=by
    have :=i.2;change (mirror r t A).k+1≤2*r;omega
  constructor
  · exact ⟨_,rfl,exactEdge i.1 k k f f (by simp only [liftPt,mirror,fill];omega),Int.le_refl _⟩
  refine ⟨k,by simp only [liftPt,mirror,fill];omega,?_⟩
  rw [Good.zero i.1 (by omega)]
  have z:=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤X.u by have :=x.2.2.1;omega)
  simp only [liftPt,fill,Large.tax,Int.one_mul]
  omega

def Block (r t : Int) (n : Nat) (b : Int) :=
  ∃ (A X Y B : Pt) (xs : List Pt), xs.length+1=n ∧ 2≤n ∧ Scan r t A X xs Y B ∧
    fits r t A X ∧ fits r t B Y ∧ toll r t A xs B=b

theorem sixes (h : Range r t) (p : Counter r t) :
    ∃ n b, Block r t (6*(n+1)) b ∧ b<0 := by
  obtain ⟨A,X,Y,B,n,xs,a,x,y,b,k,g,l,e⟩:=grow h p
  obtain ⟨u,v⟩:=pad h a x
  obtain ⟨q,z⟩:=pad h b y
  have l0 : Scan r t (mirror r t A) (liftPt r t A X) [liftPt r t A X] (liftPt r t A X) X :=
    ⟨rfl,X,v,rfl,rfl⟩
  have r0 : Scan r t Y (liftPt r t B Y) [liftPt r t B Y] (liftPt r t B Y) (mirror r t B) :=
    ⟨rfl,_,z.rev,rfl,rfl⟩
  refine ⟨n,_,⟨_,_,_,_,_,by simp [l];omega,by omega,(l0.cat g).cat r0,u,q,rfl⟩,?_⟩
  have ra:=a.2.1;have rb:=b.2.1
  have nn:=Int.mul_nonneg (show 0≤t by have :=h.ht;omega) (show 0≤r by have :=h.hr;omega)
  unfold toll;rw [cat,cat]
  have eq (U V : Pt) : fee r t [liftPt r t U V]=U.a-t*r := by simp [liftPt,fill,fee]
  have :=degree h
  rw [eq,eq];simp only [mirror];omega

theorem test (h : Range r t) :
    ¬Counter r t ↔ ∀ n b, Block r t (6*(n+1)) b → 0≤b := by
  constructor
  · rintro no n b ⟨A,X,Y,B,xs,l,_,g,f,e,rfl⟩
    by_cases s : 0≤toll r t A xs B
    · exact s
    exact False.elim (no (reflect g (by intro j;rw [j] at l;simp at l;omega) f e (by omega)))
  · intro j no
    obtain ⟨n,b,f,e⟩:=sixes h no
    exact (Int.not_le.mpr e) (j n b f)
end E612.Ash
