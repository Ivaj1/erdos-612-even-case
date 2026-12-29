import BirchGap
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}

theorem near (u : Rise r t X J) (v : Rise r t Y K)
    (h : alone r X Y) (c : X.k+Y.k≤2*r+1)
    (g : J.a-X.a+(K.a-Y.a)≤J.u-X.u) : alone r J K := by
  have :=u.down;have :=v.down
  by_cases b : J.k<X.k
  · unfold alone;rw [Good.zero v.fresh (by omega),Int.add_zero];exact u.fresh.2.2.2.2.2.2
  have e:=cheaper u v
  have l:=u.up;have :=u.size
  have :=Int.mul_nonneg (show 0≤X.k-1 by have :=u.old.2.2.2.1;omega) (show 0≤J.u-X.u by omega)
  unfold alone at *;grind

structure Grow (r t : Int) (X Y Z A B C : Pt) (p x y z w : Int) : Prop where
  old : Local r t X Y Z
  l : Rise r t X A
  mid : Rise r t Y B
  f : Rise r t Z C
  pl : 0≤p
  pr : 0≤w
  ax : A.a=X.a+x
  by' : B.a=Y.a+y
  cz : C.a=Z.a+z
  au : A.u=X.u+p+x+y
  bu : B.u=Y.u+x+y+z
  cu : C.u=Z.u+y+z+w

theorem stable (h : Grow r t X Y Z A B C p x y z w) : Local r t A B C := by
  obtain ⟨j,l,m,f,e,k,a,b,c,g,s,u⟩:=h
  have :=j.l.cap;have :=j.f.cap
  have :=l.down;have :=m.down;have :=f.down
  have :=l.size;have :=m.size;have :=f.size
  exact ⟨l.fresh,m.fresh,f.fresh,by have :=j.eq;omega,
    ⟨by omega, near l m j.l.fst (by omega) (by omega),
      near m l j.l.snd (by omega) (by omega)⟩,
    ⟨by omega, near m f j.f.fst (by omega) (by omega),
      near f m j.f.snd (by omega) (by omega)⟩⟩

def fund (r k p x y z w : Int) :=
  (2*r-k)*(p+w)+(2*r-1)*(x+z)+(4*r-k-1)*y

def funded (r : Int) (X Y Z : Pt) (p x y z w : Int) :=
  Y.a+y≤(Y.k-1)*(Y.u+x+y+z) ∨ err r X Y Z≤fund r Y.k p x y z w

theorem exactRepair (h : Grow r t X Y Z A B C p x y z w) :
    Check r t A B C ↔ funded r X Y Z p x y z w := by
  have b:=stable h
  have u:=h.mid.fresh.2.2.1
  have j:=h.mid.fresh.2.2.2.2.2.1
  have k:=h.mid.fresh.2.2.2.2.2.2
  unfold funded
  rw [←h.by',←h.bu]
  by_cases e : B.k<Y.k
  · have :=Int.mul_le_mul_of_nonneg_right (show B.k≤Y.k-1 by omega) (show 0≤B.u by omega)
    have :=h.l.down;have :=h.f.down;have :=h.old.l.cap;have :=h.old.f.cap
    have v:=exactEdge b.gY b.gX b.gZ (by omega) (by omega) b.eq
    exact ⟨fun _=>Or.inl (by omega),fun _=>v⟩
  have g : B.k=Y.k:=by have :=h.mid.down;omega
  rw [g] at j
  have m : err r A B C=err r X Y Z-fund r Y.k p x y z w := by
    unfold err fund;rw [g,h.ax,h.by',h.cz,h.au,h.bu,h.cu];grind
  rw [testAt b,m];omega
end E612.Birch
