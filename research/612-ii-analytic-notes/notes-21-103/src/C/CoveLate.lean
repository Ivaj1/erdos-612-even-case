import CoveOuter
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem plain (hr : 16≤r) (g : 2*x≤13*r) (d : 48*r≤5*(x+4*L)) :
    door r x L ∧ score r x L=14*(x+4*L) := by
  unfold door score firstCap nextCap;omega

theorem reach (b : 0≤h) (j : 2*(x+h)≤13*r) (hr : 16≤r) (i : live r x L h) :
    barrier r x L h ∧ 14*reserve r x L h≥24*(score r x L-154*h) := by
  have t:=facts b i
  have u : Lake.pay r x h≤264*h := by unfold Lake.pay fee;omega
  have v : pay4 r x h≤264*h := by unfold pay4 fee;omega
  have f:=(plain hr (by omega : 2*x≤13*r) (by omega : 48*r≤5*(x+4*L))).2
  unfold barrier reserve Lake.credit;omega

theorem arrive (hr : 16≤r) (i : live r A B h) (t : Below r A B C D M N h)
    (e : M=h) : score r A B-154*h≤score r C D := by
  induction t with
  | stop => omega
  | @move L x y z R p q w C D M N h a b s t ih =>
    have d:=roof t
    by_cases j : 2*(x+h)≤13*r
    · have l:=Below.move a b s t
      obtain ⟨f,g⟩:=reach b j hr i
      obtain ⟨n,m⟩:=Cove.late l f
      have :=Lake.prepaid (Lake.shiftRoad l (show h=h by omega) e rfl)
      rw [e,Int.sub_self] at m n
      have u:=(raised (by omega) m).2.2
      have :=(plain hr (by omega : 2*C≤13*r) u).2
      unfold reserve at n g;rw [nil4] at n;omega
    obtain ⟨k,v⟩:=transit s.toStep a i b (by omega) (by omega)
    have :=ih k (by omega)
    omega

theorem passHigh (s : Stage r A B C D p q w k N) (i : live r A B 0)
    (g : 13*r<2*A) :
    live r C D 0 ∧ score r A B+154*k≤score r C D ∧ 19*k≤(A-B)-(C-D) := by
  obtain ⟨y,z,R,u,h,n,t,f,_⟩:=s.step
  have b:=Lake.roof t
  have a:=s.start;have v:=s.debit
  have :=Lake.first s
  obtain ⟨c,d⟩:=transit u.toStep a i (by omega) (by omega) (by omega)
  have l : live r R z h := by unfold live at *;omega
  have :=arrive u.hr l t rfl
  have :=Lake.order s
  refine ⟨by unfold live at *;omega,by omega,?_⟩
  by_cases k0 : k=0
  · omega
  exact travel s (by omega) (upperSpeed u.toStep a i (by omega) (by omega) (by omega)).1
end E612.Cove
