import QuoinGate
namespace E612.Quoin
open Large HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}

theorem closeArc (h : Range r t) (a : Good r t A) (d : Good r t X) (e : Good r t B)
    (j : Good r t Y) (g : Scan r t (liftPt r t A X) X xs Y (liftPt r t B Y))
    (v : fee r t xs≤ -b-8*(t*(3*r-1))-2) : ∃ c, arc r t 1 1 1 1 c ∧ c≤ -b := by
  obtain ⟨door0,l,m,u⟩:=gates h a d
  obtain ⟨_,i,o,k⟩:=gates h e j
  have p : Scan r t tiny (door r t) [door r t,wall r t A,liftPt r t A X] (liftPt r t A X) X :=
    ⟨rfl,_,l,rfl,_,m,rfl,_,u,rfl,rfl⟩
  have q : Scan r t Y (liftPt r t B Y) [liftPt r t B Y,wall r t B,door r t] (door r t) tiny :=
    ⟨rfl,_,k.rev,rfl,_,o.rev,rfl,_,i.rev,rfl,rfl⟩
  have z:=(p.cat g).cat q
  have f:=degree h
  have w : width r t 1:=⟨by decide,by omega⟩
  refine ⟨_,⟨w,w,tiny,door r t,door r t,tiny,_,rfl,rfl,rfl,rfl,door0,door0,by simp,z,rfl⟩,?_⟩
  rw [cat,cat]
  have :=a.2.1;have :=e.2.1
  have :=Int.mul_nonneg (show 0≤t by have :=h.ht;omega) (show 0≤r by have :=h.hr;omega)
  simp [fee,wall,liftPt,fill,door] at v ⊢
  omega

theorem deep (h : Range r t) (p : Counter r t) (b : Int) (l : 0≤b) :
    ∃ c, arc r t 1 1 1 1 c ∧ c≤ -b := by
  have :=degree h
  obtain ⟨v,n,w,g,z⟩:=fromWord p (b:=b+8*(t*(3*r-1))+2) (by omega)
  obtain ⟨s,j,u⟩:=strip w 1 n
  have lo : fee r t s≤ -b-8*(t*(3*r-1))-2 := by rw [u,show 1+1=2 from rfl];omega
  have ne : s≠[] := by intro e;rw [e] at lo;simp [fee] at lo;omega
  have y:=reLeft (enlarge (g 0) (w 0)) j ne
  have x:=reRight (enlarge (g _) (w (1+n)).rev) y ne
  exact closeArc h (g _) (g _) (g _) (g _) x lo

theorem classify (h : Clock r t T j) :
    ¬Counter r t ↔ ∃ P, correct r t T j P := by
  constructor
  · intro p;obtain ⟨P,a,_⟩:=envelope h p;exact ⟨P,a⟩
  · rintro ⟨P,a⟩ p
    obtain ⟨b,v,e⟩:=deep h.range p 1 (by decide)
    have :=a.1 _ _ _ _ _ v;omega

theorem universal (h : Range r t) :
    ¬Counter r t ↔
      ∀ L x z R b, arc r t L x z R b → t-refund r t (ceilT r t) L x z R≤b := by
  have a:=canonical h (j:=0) (by decide) (by have :=degree h;omega)
  constructor
  · exact fun p _ _ _ _ _ g=>returnCost a p g
  · intro f p
    obtain ⟨b,v,e⟩:=deep h p (2*ceilT r t) (by have :=a.pos;omega)
    have :=f _ _ _ _ _ v
    have :=a.pos;have :=degree h;have :=h.ht
    unfold refund at *;omega
end E612.Quoin
