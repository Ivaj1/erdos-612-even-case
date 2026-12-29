import SeaStrip
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

def limited (ρ ξ η κ : Rat) := ∀ U k : Rat, Flow ρ ξ η U U k → k≤κ

def region (ρ l h : Rat) (P : Rat → Rat → Rat) := ∀ ξ η : Rat,
    l≤η → η≤ξ → ξ≤h → limited ρ ξ η (P ξ η)

theorem low (ρ l : Rat) (P : Rat → Rat → Rat) (h : 0≤P l l) : region ρ l l P := by
  intro ξ η a b c U k s
  have :=envelope s
  have g : ξ=l := by grind
  have d : η=l := by grind
  rw [g,d];grind

def budget (ρ e ξ η κ : Rat) (P : Rat → Rat → Rat) :=
  ∀ z : Rat, η≤z → z≤ξ → ∃ (μ : Rat) (G : Rat → Rat),
    Offer ρ e ξ η z μ G ∧ μ*(ξ-max e z)+G z-G η+(if z≤e then P e z else 0)≤κ

theorem addStrip {P : Rat → Rat → Rat} (h : region ρ l e P)
    (a : l≤η) (b : η≤ξ) (d : e≤ξ) (v : budget ρ e ξ η κ P) :
    limited ρ ξ η κ := by
  intro U k s
  have a0:=envelope s
  by_cases t : U≤e
  · obtain ⟨z,i,j,u,w,c⟩:=split s t d
    have :=envelope u
    obtain ⟨μ,G,r,ok⟩:=v z (by grind) (by grind)
    have f:=atFlow r u (by grind) (by grind) (by grind) (by grind)
    have g:=h e z (by grind) (by grind) (by grind) U j w
    rw [Rat.max_def,ite_eq_left (by grind : z≤e)] at ok
    split at ok <;> grind
  obtain ⟨μ,G,r,ok⟩:=v U (by grind) (by grind)
  have :=atFlow r s (by grind) (by grind) (by grind) (by grind)
  rw [Rat.max_def,ite_eq_right t] at ok
  split at ok <;> grind

theorem extend {P Q : Rat → Rat → Rat} (h : region ρ l e P)
    (onLeft : ∀ x y, l≤y → y≤x → x≤e → P x y≤Q x y)
    (onRight : ∀ x y, l≤y → y≤x → e<x → x≤f → budget ρ e x y (Q x y) P) :
    region ρ l f Q := by
  intro x y g p t
  by_cases b : x≤e
  · intro U k s
    exact Rat.le_trans (h x y g p b _ _ s) (onLeft _ _ g p b)
  exact addStrip h g p (by grind) (onRight x y g p (by grind) t)

def boundary (r : Int) := ∀ A B X Y h N y z R p q w,
    1≤A → 1≤B → sector r A B →
    Below r A B X Y h N h → Window r Y X y z R p q w → p+q+w≤26 →
    limited (level r) (reduc X) (reduc Y) (((2*h-Reef.tag r A B:Int):Rat)/2)

theorem sufficient (ok : boundary r) : allEntries r := by
  intro A B g i u X Y h N y z R p q w ξ κ a s b t
  have :=ok A B X Y h N y z R p q w g i u a s b ξ κ t
  have :=Rat.div_mul_cancel (a:=((2*h-Reef.tag r A B:Int):Rat)) (b:=2) (by decide)
  grind
end E612.Sea
