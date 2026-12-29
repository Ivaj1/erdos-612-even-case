import CrestPay
import CoveStage
namespace E612.Rung
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem gate (j : Crest.zone r x L) (hr : 16≤r) :
    Cove.door r x L ∧ 179*r≤16*(x+4*L) := by
  have :=Crest.limits r x L
  unfold Crest.zone Cove.door at *
  omega

theorem speed (s : Step r L x y z R p q w) (a : L≤x)
    (j : Crest.zone r x L) (v : p+q+w≤26) :
    11*(27-p-q-w)≤4*(q-p)-(q-w) := by
  by_cases k : 19*(27-p-q-w)≤2*q-p-w
  · exact Cove.fast s v a (gate j s.hr).1 k
  have f:=(Crest.fast s v a j).2 (by omega)
  have :=s.hp;have :=s.hw;have :=s.left;have :=s.hr
  have :=j.2;have :=Crest.limits r x L
  obtain ⟨_,_,_,_,u⟩:=upperClip s v
  rcases f with ⟨rfl,t⟩|⟨t,t',t''⟩
  · by_cases c : 9≤p
    · have :=u 1 4 21 2 (by omega) (by omega) (by omega) (by omega);omega
    omega
  by_cases c : q=15
  · subst q
    by_cases b : 7≤p
    · have :=u 4 11 61 5 (by omega) (by omega) (by omega) (by omega);omega
    omega
  by_cases c : q=16
  · subst q
    by_cases b : 8≤p
    · have :=u 1 4 12 7 (by omega) (by omega) (by omega) (by omega);omega
    omega
  omega

theorem gain (s : Stage r A B C D p q w k N) (j : Crest.zone r A B) :
    A+4*B+11*k≤C+4*D := by
  have t:=Lake.first s
  have l:=(gate j (by omega)).1
  by_cases d : 0<k
  · obtain ⟨_,_,_,u,_⟩:=s.step
    have :=Cove.raiseBy s l d (speed u.toStep s.start j (by omega))
    omega
  have :=(Cove.pass s l).2;omega
end E612.Rung
