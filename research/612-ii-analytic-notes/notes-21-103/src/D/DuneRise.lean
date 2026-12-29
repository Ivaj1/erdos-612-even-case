import DuneRate
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def Lift (S : CurveR) := ∀ {r z p q w : Int} {ξ η α β τ : Rat},
    Tally r z p q w → 0≤τ → β≤z → ξ-α=((q:Rat)-w)*τ → β-η=((q:Rat)-p)*τ →
    576*ξ+S r η+2016*(weight p q w*τ)≤576*α+S r β
def Ahead (S Q : CurveR) := ∀ ρ η, S ρ η≤Q ρ η

theorem pairLow (S Q : CurveR) : Ahead (lower S Q) Q := by
  intro ρ η;unfold lower;rw [Rat.min_def];grind

theorem mixLow {S Q : CurveR} {T : Gate}
    (l : Lift S) (h : Ahead S Q)
    (u : ∀ {r z : Int} {β : Rat}, β≤z → beam b c r β<Q r β → T r z)
    (v : ∀ {r z p q w : Int}, Tally r z p q w → T r z →
      576*(q-w)+2016*(27-p-q-w)≤b*(q-p)) :
    Lift (lower S (beam b c)) := by
  intro r z p q w ξ η α β τ t d f g j
  have k:=l t d f g j
  have m:=h r β
  unfold lower
  rw [Rat.min_def,Rat.min_def]
  by_cases e : S r β≤beam b c r β
  · grind
  have vv:=gain (c:=c) (r:=r) d (v t (u f (by grind))) g j
  grind

theorem rising0 : Lift h0 := by
  intro r z p q w ξ η α β τ t d f g j
  exact gain d t.1 g j

theorem rising1 : Lift h1 := by
  refine mixLow (T:=trigger1) rising0 (Q:=beam 4896 0) (by intro a b;exact Rat.le_refl) ?_ ?_
  · intro r z β l u
    unfold trigger1
    unfold beam at u
    apply Rat.intCast_le_intCast.mp;grind
  intro r z p q w t e
  exact t.2.1 e

theorem rising2 : Lift h2 := by
  refine mixLow (T:=trigger2) rising1 (Q:=beam 3744 576) (pairLow _ _) ?_ ?_
  · intro r z β l u
    unfold trigger2
    unfold beam at u
    apply Rat.intCast_le_intCast.mp;grind
  intro r z p q w t e
  exact t.2.2.1 e

theorem rising3 : Lift h3 := by
  refine mixLow (T:=trigger3) rising2 (Q:=beam 2880 1152) (pairLow _ _) ?_ ?_
  · intro r z β l u
    unfold trigger3
    unfold beam at u
    apply Rat.intCast_le_intCast.mp;grind
  intro r z p q w t e
  exact t.2.2.2.1 e

theorem rising4 : Lift h4 := by
  refine mixLow (T:=trigger4) rising3 (Q:=beam 2448 1476) (pairLow _ _) ?_ ?_
  · intro r z β l u
    unfold trigger4
    unfold beam at u
    apply Rat.intCast_le_intCast.mp;grind
  intro r z p q w t e
  exact t.2.2.2.2.1 e

theorem rising5 : Lift h5 := by
  refine mixLow (T:=trigger5) rising4 (Q:=beam 2304 1620) (pairLow _ _) ?_ ?_
  · intro r z β l u
    unfold trigger5
    unfold beam at u
    apply Rat.intCast_le_intCast.mp;grind
  intro r z p q w t e
  exact t.2.2.2.2.2.1 e

theorem rising6 : Lift h6 := by
  refine mixLow (T:=trigger6) rising5 (Q:=beam 1584 2700) (pairLow _ _) ?_ ?_
  · intro r z β l u
    unfold trigger6
    unfold beam at u
    apply Rat.intCast_le_intCast.mp;grind
  intro r z p q w t e
  exact t.2.2.2.2.2.2.1 e

theorem rising7 : Lift h7 := by
  refine mixLow (T:=trigger7) rising6 (Q:=beam 1152 3708) (pairLow _ _) ?_ ?_
  · intro r z β l u
    unfold trigger7
    unfold beam at u
    apply Rat.intCast_le_intCast.mp;grind
  intro r z p q w t e
  exact t.2.2.2.2.2.2.2 e

end E612.Dune
