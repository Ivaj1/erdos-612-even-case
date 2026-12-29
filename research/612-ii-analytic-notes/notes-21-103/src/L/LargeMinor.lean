import LargeCycle
namespace E612.Large
set_option maxHeartbeats 5200000
set_option linter.unusedVariables false
variable {r τ n P p H C e x B i j m w U D q a b : Int}

def lateral (r τ P H C : Int) :=
  if r=6 then (τ*(3*r-1)-2*H-9*(P+C)+6)/7 else (H+P+C+2)/3

theorem short (s : Data r τ n P p H C e) (hr : r≤6)
    (u : U=lateral r τ P H C)
    (d : D=P+C) (j' : j=if r=6 then (4:Int) else 3) :
    n=1 ∧ 1≤U ∧ 1≤H+D ∧ 1≤U+D ∧ 1≤τ*(3*r-1)+U-2*H-D ∧
    H+D≤2*(τ*(3*r-1)) ∧ τ*(3*r-1)+U-2*H-D≤2*(τ*(3*r-1)) ∧
    j≤r ∧ H+D≤j*U ∧ τ*(3*r-1)+U-2*H-D≤(2*r-j)*(U+D) ∧
    1-τ+(r-2)*(2*P+1-3*τ)+(3*U-3*τ+D)+(r-1)*(2*P+1-3*τ)<0 := by
  have h := s.rank;have := s.size;have := s.rem;have := s.rangeE
  have := s.seam;have := s.res;have := s.count
  subst U D j
  unfold lateral
  rcases (show r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl <;>
    simp only [show ¬(4:Int)=6 by decide,show ¬(5:Int)=6 by decide,ite_false,ite_true] <;> omega

theorem single (s : Data r τ n P p H C e) (hr : r≤6)
    (u : U=lateral r τ P H C) (d : D=P+C) :
    Walk r τ (H+D) H H (H+D) (3*U-3*τ+D) := by
  obtain ⟨_,hu,hx,hq,hy,bx,by0,hj,ix,iy,_⟩ := short s hr u d rfl
  have v := s.rank
  let y := τ*(3*r-1)+U-2*H-D
  have nx := count hx hu ix
  have ny : num y (U+D)≤2*r-(if r=6 then (4:Int) else 3) := count hy hq iy
  have fx : Good r τ ⟨H+D,U,num (H+D) U⟩ := basic hx hu bx (by omega)
  have fy : Good r τ ⟨y,U+D,num y (U+D)⟩ := basic hy hq by0 (by omega)
  have ux : Port r τ (H+D) H ⟨H+D,U,num (H+D) U⟩ := ⟨rfl,fx,.inl (by simp only;omega)⟩
  refine ⟨_,_,ux,ux,?_⟩
  intro A B ha hb
  have xy : num (H+D) U + num y (U+D) ≤ 2*r := by omega
  have a1 := exactEdge fx ha.2.1 fy (ux.bond ha) xy (by
    rw [ha.1];change H+(H+D)+y=τ*(3*r-1)+U;unfold y;omega)
  have a2 := exactEdge fy fx fx (by rw [Int.add_comm]; exact xy) (by rw [Int.add_comm];exact xy) (by
    change H+D+y+(H+D)=τ*(3*r-1)+(U+D);unfold y;omega)
  have a3 := exactEdge fx fy hb.2.1 xy (ux.bond hb) (by
    rw [hb.1];change y+(H+D)+H=τ*(3*r-1)+U;unfold y;omega)
  rw [show 3*U-3*τ+D=U-τ+(U+D-τ)+(U-τ) by omega]
  exact ((Segment.one a1).join (.one a2)).join (.one a3)
end E612.Large
