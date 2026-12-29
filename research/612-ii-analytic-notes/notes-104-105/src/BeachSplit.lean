import BeachFlank
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}

variable {D E F O O' : Pt} {s : List Pt}
theorem splice (left : flank r t A.a O.a xs C X)
    (right : flank r t B.a O'.a ys D V)
    (m : side r t X) (b : side r t Z) (u : side r t U) (w : side r t V)
    (i : Check r t C X Y) (j : Check r t X Y Z) (k : Check r t Y Z U)
    (l : Check r t Z U V) (n : Check r t U V D)
    (len : s.length=xs.length+5+ys.length)
    (budget : fee r t xs+fee r t [X,Y,Z,U,V]+fee r t ys≤fee r t s) :
    detour r t A O s O' B := by
  obtain ⟨A',J',a1,a2,el⟩:=attach left m b (B:=U) ⟨u.1.1,u.1.2.1⟩
    (ys:=[X,Y,Z]) (by simp) ⟨rfl,_,i,rfl,_,j,rfl,_,k,rfl,rfl⟩
  obtain ⟨B',K',b1,b2,er⟩:=attach right w u (B:=Z) ⟨b.1.1,b.1.2.1⟩
    (ys:=[V,U]) (by simp) ⟨rfl,_,n.rev,rfl,_,l.rev,rfl,rfl⟩
  refine ⟨_,_,_,_,_,_,_,_,_,_,a1.symm,a2.symm,b2.symm,b1.symm,el,twist er,?_,?_,?_⟩
  · simp;omega
  · simp;omega
  rw [cat,turnFee,cat,show fee r t [V,U]=fee r t [U,V] from turnFee (xs:=[U,V])]
  have t0:=cat r t [X,Y,Z] [U,V]
  simp only [List.cons_append,List.nil_append] at t0
  have :=zero r t Z.a U.a;omega

theorem mkPoint (h : Range r t) (g : width r t a) (e : 1≤p)
    (m : a≤q*p) (hi : q≤2*r) :
    ∃ J, Good r t J ∧ J.a=a ∧ J.u=p ∧ J.k≤q := by
  have b : num a p≤q := by
    have :=(ceil_spec g.1 e).2.1
    by_cases w : q<num a p
    · have :=Int.mul_le_mul_of_nonneg_right (show q≤num a p-1 by omega) (show 0≤p by omega)
      omega
    omega
  exact ⟨_,basic g.1 e g.2 (by omega),rfl,rfl,b⟩

theorem times (h : 1≤x) (e : x≤q*p) (l : 0≤q) : 1≤p := by
  by_cases w : p≤0
  · have :=Int.mul_nonneg l (show 0≤ -p by omega);grind
  omega
end E612.Beach
