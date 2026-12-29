import JettyRound
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

variable {c : Int}
theorem via (hr : 16≤r) (hq : 63≤q) (ha : 1≤A) (hz : 1≤z)
    (ca : 2*A≤27*r-10) (hp : 1≤p) (hx : x≤(2*r-1)*p-1)
    (e : 8≤c ∨ p+8≤2*c) (b : 8≤c ∨ A≤x ∨ p+9≤2*c ∧ 4*A≤2*x+27*r-10) :
    fit r q A z c := by
  by_cases h : 8≤c
  · exact loadAt hr hq ha hz ca (by omega) (by intro l;omega)
  exact side hr hq ha hz ca hp hx (e.resolve_left h) (b.resolve_left h)

theorem cut (s : pivot r q A B C D) (e : 118≤q) :
    ∃ P T u v, 63≤u ∧ 63≤v ∧ u<q ∧ v<q ∧ u+v=q+9 ∧
      (B≤A → D≤C → T≤P) ∧ pivot r u A B P T ∧ pivot r v P T C D := by
  obtain ⟨P,T,u,v,d⟩:=divide s e
  obtain ⟨l,k,f,g⟩:=d.small
  obtain ⟨a,b⟩:=smaller s
  have j:=d.px;have h:=d.pt
  have g1:=s.start;have g2:=s.finish;have g3:=d.middle
  have l0:=s.hL;have l1:=s.hR
  unfold sector at g1 g2 g3
  refine ⟨P,T,u,v,l,k,f,g,d.costs,d.ordered,?_,?_⟩
  · apply (criterion s.hr (by omega) s.hx s.hL j h s.start d.middle).mpr
    exact ⟨via s.hr l s.hx h (by omega) s.hp a d.left1 (.inr (.inl (by omega))),
      via s.hr l h s.hx (by omega) s.hw b d.right1 d.bSide⟩
  apply (criterion s.hr (by omega) j h s.hR s.hz d.middle s.finish).mpr
  exact ⟨via s.hr k j s.hz (by omega) s.hp a d.left2 d.aSide,
    via s.hr k s.hz j (by omega) s.hw b d.right2 (.inr (.inl (by omega)))⟩
end E612.Jetty
