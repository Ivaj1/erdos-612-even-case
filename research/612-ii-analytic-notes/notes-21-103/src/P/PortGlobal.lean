import PortBarrier
namespace E612.Port
open Sea Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem above (a : sector r A B) (hr : 80≤r) (g : 1≤B)
    (t : Below r A B X Y h N h) (s : Window r Y X y z R p q w) (v : p+q+w≤26) :
    goal r≤ramp r X Y+40040*406*(2*h-tag r A B) := by
  let k := 7-tag r A B
  have k0 : 0≤k := by unfold k;have :=Reef.tagBound (by omega) a;omega
  have eq : tag r A B=7-k := by unfold k;omega
  have e : B≤A := (Bank.ends (Lake.forget t)).1
  have e1 : 0≤h :=(Lake.roof t).1
  by_cases f : 2*r≤2*h-tag r A B
  · have :=s.hL;have :=s.start.1
    have d : 0≤ramp r X Y := by
      have u : 0≤over r X Y := by unfold over;omega
      have l : 0≤Basin.mask r X Y ∧ Basin.mask r X Y≤10*r := by unfold Basin.mask;omega
      have b : Basin.paid r X Y≤2*r := by unfold Basin.paid;omega
      have w : -440*76*r≤Basin.ceilPrice r X := by unfold Basin.ceilPrice;omega
      unfold ramp Basin.pool Basin.line13;omega
    unfold goal;omega
  have h0 :=distance (by omega : 16≤r) e g (Int.le_refl (tag r A B))
  have b0 : 14*r-51-k≤A+B ∨ 27*r-57-k≤2*A+B := by omega
  by_cases d : goal r≤ramp r A B+40040*406*(k-7)
  · have :=flow t hr rfl;omega
  obtain ⟨x,L,I,l,⟨a0,j,y',z',R',p',q',w',u,low⟩,c,m,n,o⟩:=before t s v
  have y:=choice a hr k0 b0 g (by omega)
  have f0 : pair r (2*x+L+(25*I+12*k)) (79*(2*x+L)+324*L+67*(25*I+12*k)) := by
    unfold pair at *;omega
  have :=onContact u hr (by omega : 0≤25*I+12*k) low f0
  have :=flow j hr rfl
  unfold goal;omega

theorem universal (a : sector r A B) (hr : 80≤r) (g : 1≤B)
    (t : Below r A B X Y h N h) (s : Window r Y X y z R p q w) (v : p+q+w≤26) :
    40040*(3678*r-28000) ≤ 100*Basin.pool r X Y+40040*2030*(2*h-tag r A B) := by
  have l : over r X Y=0 := by
    by_cases q0 : 0<over r X Y
    · have :=neutralOnly s hr (by omega) q0;omega
    unfold over at *;omega
  have :=above a hr g t s v
  unfold goal ramp at this;rw [l] at this;omega
end E612.Port
