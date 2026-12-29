import PortStrip
namespace E612.Port
open Sea Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def ramp (r x L : Int) := 20*Basin.pool r x L+3*40040*over r x L

theorem advance (s : Step r L x y z R p q w) (a : 0<over r x L) :
    over r x L-over r R z ≤ max (2*(q-w)) (4*(q-w)+24*(q-p)) := by
  have :=s.left;have :=s.right;unfold over at *;omega

theorem checkGain (s : Step r L x y z R p q w) (j : 28≤p+q+w)
    (a : 0<over r x L) (d : 24*(p+q+w-27)<over r x L-over r R z) :
    240*(Basin.paid r R z-Basin.paid r x L)+35*(Basin.mask r R z-Basin.mask r x L)+
    21*(over r x L-over r R z) ≤ 140*(13*(q-p)-2*(q-w))+5684*(p+q+w-27) := by
  have e:=advance s a
  have b : Basin.paid r R z-Basin.paid r x L ≤ max 0 (w-p) := by
    have :=s.left;have :=s.right;unfold Basin.paid;omega
  have c:=Basin.spread s
  have :=s.hp;have :=s.hw;have :=(Hill.low s).1
  have :=Lake.horizontal s (by have :=s.hr;have :=s.hL;unfold over at a;omega)
  by_cases f : 2*(q-w)>24*(p+q+w-27)
  · omega
  by_cases i : 0≤q-w
  · omega
  omega

theorem checkFlat (s : Window r L x y z R p q w) (hr : 80≤r) (g : p+q+w≤27)
    (e : 0<over r x L) :
    240*(Basin.paid r R z-Basin.paid r x L)+35*(Basin.mask r R z-Basin.mask r x L)+
    21*(over r x L-over r R z) ≤ 140*(13*(q-p)-2*(q-w))+5684*(p+q+w-27) := by
  obtain ⟨m,f,i,h⟩:=neutralOnly s hr g e
  have :=s.hw;have :=masks s hr g e
  have :=advance s.toStep e;omega

theorem sloping (s : Window r L x y z R p q w) (hr : 80≤r) (l : L≤x)
    (e : 0<over r x L) :
    ramp r x L-ramp r R z≤40040*812*(p+q+w-27) := by
  have k:=s.left;have :=s.right
  by_cases t : 28≤p+q+w ∧ over r x L-over r R z≤24*(p+q+w-27)
  · have :=Basin.poolStep s.toStep l
    unfold ramp;omega
  have d : 240*(Basin.paid r R z-Basin.paid r x L)+35*(Basin.mask r R z-Basin.mask r x L)+
    21*(over r x L-over r R z) ≤ 140*(13*(q-p)-2*(q-w))+5684*(p+q+w-27) := by
    by_cases h : 28≤p+q+w
    · exact checkGain s.toStep h e (by omega)
    exact checkFlat s hr (by omega) e
  have f : Basin.ceilPrice r x-Basin.ceilPrice r R≤880*(x-R) := by
    have w : 0≤r/5 := by omega
    unfold Basin.ceilPrice;unfold over at e;omega
  unfold ramp Basin.pool Basin.line13;omega
end E612.Port
