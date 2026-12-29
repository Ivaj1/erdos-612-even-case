import BroadCap
namespace E612.Large.Broad
set_option maxHeartbeats 5200000
set_option linter.unusedVariables false
variable {r τ n P p H C e x B i j m w U D q a b : Int}

theorem outer (s : Data r τ n P p H C e)
    (lo : H+n*P+C+(P-1)≤x) (hi : x≤r*P) :
    Walk r τ x H (x-(P-1)) H (2*P+1-3*τ) := by
  let y := τ*(3*r-1)+P-H-x
  obtain ⟨lx,ux,bx,ly,uy,by0,pay⟩ := edgeBounds s lo hi
  have h := bounds s
  have hp : 1≤P := by omega
  have hx := count lx hp bx
  have hy : num y P≤2*r-2 := count ly hp by0
  have f := basic lx hp ux (by omega)
  have g : Good r τ ⟨y,P,num y P⟩ := basic ly hp uy (by omega)
  have u := s.seam
  have px : Port r τ x H ⟨x,P,num x P⟩ := ⟨rfl,f,.inr ⟨u.2,hx⟩⟩
  have py : Port r τ y H ⟨y,P,num y P⟩ := ⟨rfl,g,.inr ⟨u.2,hy⟩⟩
  have cy := capPort s y;have cz := capPort s (x-(P-1))
  refine ⟨_,_,px,cz,?_⟩
  intro L T hl ht
  have kx := (ceil_spec lx hp).2.2.1
  have ky := (ceil_spec (show 1≤y by exact ly) hp).2.2.1
  have l : x+y≤2*r*P := by unfold y;omega
  have c1 : Check r τ L ⟨x,P,num x P⟩ ⟨y,P,num y P⟩ := by
    refine ⟨f,?_,?_⟩
    · rw [hl.1];change H+x+y=τ*(3*r-1)+P;unfold y;omega
    rw [px.zero hl];simp only [tax]
    rw [Int.sub_mul];omega
  have c2 : Check r τ ⟨x,P,num x P⟩ ⟨y,P,num y P⟩ (cap H) := by
    refine ⟨g,?_,?_⟩
    · change x+y+H=τ*(3*r-1)+P;unfold y;omega
    rw [py.zero cy];simp only [tax]
    rw [Int.sub_mul];omega
  have c3 := exactEdge cy.2.1 g ht.2.1 (cy.bond py) (cz.bond ht) (by
    rw [ht.1]; change y+H+(x-(P-1))=τ*(3*r-1)+1
    unfold y;omega)
  rw [show 2*P+1-3*τ=P-τ+(P-τ)+(1-τ) by omega]
  exact ((Segment.one c1).join (.one c2)).join (.one c3)

theorem outerRun (s : Data r τ n P p H C e) (hm : 1≤m)
    (hi : H+n*P+C+m*(P-1)≤r*P) :
    Walk r τ (H+n*P+C+m*(P-1)) H (H+n*P+C) H (m*(2*P+1-3*τ)) := by
  have hb := bounds s
  obtain ⟨i,hi'⟩ : ∃ i : Nat, m=(i:Int)+1 := ⟨(m-1).toNat,by omega⟩
  induction i generalizing m with
  | zero =>
    rw [show m=1 by omega,Int.one_mul,Int.one_mul]
    rw [show m=1 by omega,Int.one_mul] at hi
    have h := outer s (Int.le_refl _) hi
    rw [Int.add_sub_cancel] at h
    exact h
  | succ i ih =>
    have d : H+n*P+C+(m-1)*(P-1)≤r*P := by grind
    have hh := ih (m:=m-1) (by omega) d (by omega)
    have := Int.mul_nonneg (show 0≤m-1 by omega) (show 0≤P-1 by omega)
    have l := outer s (by grind) hi
    rw [show H+n*P+C+m*(P-1)-(P-1)=H+n*P+C+(m-1)*(P-1) by grind] at l
    have h := l.join hh
    rw [show 2*P+1-3*τ+(m-1)*(2*P+1-3*τ)=m*(2*P+1-3*τ) by grind] at h
    exact h
end E612.Large.Broad
