import BeachLift
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}

theorem reverseScan (u : Scan r t A X xs Z B) : Scan r t B Z xs.reverse X A := by
  induction xs generalizing A X with
  | nil => simp [Scan] at *;exact ⟨u.2.symm,u.1.symm⟩
  | cons D xs ih =>
    rw [Scan] at u
    obtain ⟨rfl,Y,l,m⟩:=u
    rw [List.reverse_cons]
    exact (ih m).cat (show Scan r t Y X [X] X A from ⟨rfl,A,l.rev,rfl,rfl⟩)

theorem turn (u : arc r t L x z R b) : arc r t R z x L b := by
  obtain ⟨l,v,A,X,Z,B,s,rfl,rfl,rfl,rfl,f,g,n,h,rfl⟩:=u
  exact ⟨v,l,B,Z,X,A,s.reverse,rfl,rfl,rfl,rfl,g,f,by simp [n],reverseScan h,
    by simp [fee,List.sum_reverse]⟩

theorem stay (g : Good r t X) : Rise r t X X := ⟨g,g,by omega,by omega,by omega⟩

theorem both (s : Scan r t X Y ys Z B) (t1 : side r t Z) (t2 : side r t B)
    (k : Check r t A X Y) : Good r t Y ∧ X.k+Y.k≤2*r+1 := by
  cases ys with
  | nil =>
    rw [Scan] at s;obtain ⟨rfl,rfl⟩:=s
    exact ⟨t2.1,by have :=t1.2;have :=t2.2;omega⟩
  | cons =>
    rw [Scan] at s;obtain ⟨_,_,f,_⟩:=s
    exact ⟨f.1,together k f⟩

theorem margin (h : Range r t) (u : width r t L) (v : width r t f) (l : L≤f) :
    Rise r t (fill L L) (fill f f) := by
  exact ⟨(one h u (by omega)).1,(one h v (by omega)).1,l,by simp [fill],by simp [fill]⟩

theorem riseLeft (h : Range r t) (u : arc r t L x z R b)
    (v : width r t f) (w : width r t g) (l : L≤f) (m : x≤g) :
    ∃ a, z≤a ∧ arc r t f g a R (b+g-x) := by
  obtain ⟨l0,r0,A,X,Z,B,s,rfl,rfl,rfl,rfl,f1,g1,n,z0,rfl⟩:=u
  have a0:=one h l0 (show A.a≤A.a by omega)
  have b0:=one h r0 (show B.a≤B.a by omega)
  have e:=reLeft (A:=A) (B:=fill A.a A.a) ⟨rfl,.inr ⟨f1.2,a0⟩⟩ z0 n
  have d:=reRight (A:=B) (B:=fill B.a B.a) ⟨rfl,.inr ⟨g1.2,b0⟩⟩ e n
  have aa:=margin h l0 v l
  obtain ⟨J,j,j0,j1⟩:=raisePoint f1.1 m w (p:=X.u+(f-A.a)+(g-X.a)) (by omega)
  have js : side r t J:=⟨j.fresh,by have :=j.down;have :=f1.2;omega⟩
  have kl : (fill A.a A.a).k+X.k≤2*r+1:=by have :=a0.2;have :=f1.2;omega
  cases s with
  | nil => contradiction
  | cons l1 s =>
    rw [Scan] at d
    obtain ⟨rfl,Y,i1,i2⟩:=d
    obtain ⟨yy,jk⟩:=both i2 g1 b0 i1
    have t0 : f+J.a+Y.a=t*(3*r-1)+J.u := by
      have :=i1.2.1;simp only [fill] at this;omega
    cases s with
    | nil =>
      rw [Scan] at i2;obtain ⟨rfl,rfl⟩:=i2
      have a:=contact j aa (stay yy) i1 kl jk t0
      exact ⟨J.a,by omega,v,r0,_,J,J,fill B.a B.a,[J],rfl,j0,rfl,rfl,js,js,by simp,
        ⟨rfl,_,a,rfl,rfl⟩,by simp [fee];omega⟩
    | cons l2 s =>
      rw [Scan] at i2
      obtain ⟨rfl,U,i3,i4⟩:=i2
      obtain ⟨gg,gl⟩:=both i4 g1 b0 i3
      obtain ⟨K,k,k0,k1⟩:=raisePoint yy (show Y.a≤Y.a by omega)
        ⟨yy.1,yy.2.1⟩ (p:=Y.u+g-X.a) (by omega)
      have a:=contact j aa k i1 kl jk (by simp only [fill];omega)
      have c:=contact k j (stay gg) i3 jk gl (by have :=i3.2.1;omega)
      by_cases az : s=[]
      · subst s;rw [Scan] at i4;obtain ⟨rfl,rfl⟩:=i4
        exact ⟨Y.a,by omega,v,r0,_,J,K,fill B.a B.a,[J,K],rfl,j0,k0,rfl,js,
          ⟨k.fresh,by have :=k.down;have :=g1.2;omega⟩,by simp,
          ⟨rfl,_,a,rfl,_,c,rfl,rfl⟩,by simp [fee];omega⟩
      have i5:=reLeft (B:=K) ⟨k0.symm,.inl (by omega)⟩ i4 az
      exact ⟨Z.a,by omega,v,r0,_,J,Z,fill B.a B.a,J::K::s,rfl,j0,rfl,rfl,js,g1,by simp,
        ⟨rfl,_,a,rfl,_,c,i5⟩,by simp [fee];omega⟩

theorem riseRight (h : Range r t) (u : arc r t L x z R b)
    (v : width r t f) (w : width r t g) (l : R≤f) (m : z≤g) :
    ∃ a, x≤a ∧ arc r t L a g f (b+g-z) := by
  obtain ⟨a,e,k⟩:=riseLeft h (turn u) v w l m
  exact ⟨a,e,turn k⟩
end E612.Beach
