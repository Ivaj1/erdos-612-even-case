import CedarOrder
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}

structure Tile (r t a : Int) (X : Pt) (b i j : Int) : Prop where
  good : Good r t X
  lw : width r t a
  rw : width r t b
  rule : a+X.a+b=t*(3*r-1)+X.u
  pos : 0≤i
  endpos : 0≤j
  budget : i+j≤slack X
  edgeL : X.k=2*r → a≤i
  edgeR : X.k=2*r → b≤j

theorem Tile.flip (s : Tile r t a X b i j) : Tile r t b X a j i :=
  ⟨s.good,s.rw,s.lw,by have :=s.rule;omega,s.endpos,s.pos,by have :=s.budget;omega,s.edgeR,s.edgeL⟩

theorem Tile.lhs (s : Tile r t a X b i j) : Face r t X a i :=
  ⟨s.good,s.lw,by have :=s.rule;have :=s.rw.1;omega,s.pos,
     by have :=s.budget;have :=s.endpos;omega⟩

theorem Tile.rhs (s : Tile r t a X b i j) : Face r t X b j := s.flip.lhs

theorem Tile.read (s : Tile r t A.a X B.a i j)
    (p : Large.tax r X A≤i) (q : Large.tax r X B≤j) : Check r t A X B := by
  have h:=s.budget;unfold slack at h;exact ⟨s.good,s.rule,by omega⟩

theorem Tile.pad (s : Tile r t a X b i j) (H : Range r t) :
    Large.tax r X (liftPt r t (fill a a) X)≤i := by
  have w:=s.lw.1;have g:=s.good.1;have v:=s.good.2.2.2.2.1
  have j:=degree H;have p:=s.pos
  simp only [Large.tax,liftPt,fill]
  by_cases e : X.k=2*r
  · rw [e,Int.sub_self,Int.zero_mul];have :=s.edgeL e;omega
  have z:=Int.mul_le_mul_of_nonneg_right (show 1≤2*r-X.k by omega)
    (show 0≤t*(3*r-1)+a+X.a by omega)
  rw [Int.one_mul] at z;omega

theorem place (H : Range r t) (p : Check r t A X B)
    (l : Good r t A) (f : Good r t B) :
    Tile r t A.a X B.a (Large.tax r X A) (Large.tax r X B) := by
  refine ⟨p.1,⟨l.1,l.2.1⟩,⟨f.1,f.2.1⟩,p.2.1,by unfold Large.tax;omega,
    by unfold Large.tax;omega,by unfold slack;have :=p.2.2;omega,?_,?_⟩
  all_goals intro e;unfold Large.tax;rw [e,Int.sub_self,Int.zero_mul];omega

end E612.Cedar
