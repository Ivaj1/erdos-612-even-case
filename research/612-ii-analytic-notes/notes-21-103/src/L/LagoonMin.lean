import LagoonSharp
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

abbrev Curve := Int → Int → Int
abbrev Account := Int → Int → Int → Int → Int
abbrev Gate := Int → Int → Prop
variable {F₁ F₂ F₃ Q : Account} {G₁ G₂ G₃ : Curve} {T : Gate}

def plain (_ _ : Int) := True

structure Safe (T : Gate) (F : Account) (G : Curve) : Prop where
  start : ∀ r x L, F r x L 0=576*x+G r L
  move : ∀ {r L x y z R p q w h : Int}, Step r L x y z R p q w → L≤x → 2*x≤15*r →
    T r z → 0≤h → p+q+w-27≤h → F r x L h≤F r R z (h-(p+q+w-27))
  part : ∀ {r L x y z R p q w v k : Int}, Step r L x y z R p q w → L≤x → 2*x≤15*r →
    T r z → v=27-p-q-w → 0≤k → k≤v →
    576*(v*x-k*(q-w))+G (v*r) (v*L+k*(q-p))≤v*F r R z (v-k)

def meet (F₁ F₂ : Account) : Account := fun r x L h => min (F₁ r x L h) (F₂ r x L h)
def clip (G₁ G₂ : Curve) : Curve := fun r L => min (G₁ r L) (G₂ r L)
def Least (F₁ F₂ : Account) := ∀ r x L h, F₁ r x L h≤F₂ r x L h

def Trigger (F₁ F₂ : Account) (T : Gate) := ∀ {r x L h : Int},
  16≤r → 0≤h → F₂ r x L h<F₁ r x L h → T r L

theorem mix (a : Safe plain F₁ G₁) (b : Safe T F₂ G₂) (e : Trigger F₁ F₂ T) :
    Safe plain (meet F₁ F₂) (clip G₁ G₂) := by
  constructor
  · intro r x L
    unfold meet clip
    rw [a.start,b.start]
    omega
  · intro r L x y z R p q w h s d g _ u v
    have :=a.move s d g trivial u v
    unfold meet
    by_cases c : F₂ r R z (h-(p+q+w-27))<F₁ r R z (h-(p+q+w-27))
    · have :=b.move s d g (e s.hr (by omega) c) u v;omega
    omega
  intro r L x y z R p q w v k s d g _ f u t
  have lt:=a.part s d g trivial f u t
  unfold meet clip
  by_cases c : F₂ r R z (v-k)<F₁ r R z (v-k)
  · have :=b.part s d g (e s.hr (by omega) c) f u t
    rw [show min (F₁ r R z (v-k)) (F₂ r R z (v-k))=F₂ r R z (v-k) by omega];omega
  rw [show min (F₁ r R z (v-k)) (F₂ r R z (v-k))=F₁ r R z (v-k) by omega];omega

theorem nextOn (e : Trigger F₂ F₃ T) : Trigger (meet Q F₂) F₃ T := by
  intro r x L h hr h0 v
  unfold meet at v;exact e (x:=x) hr h0 (by omega)

end E612.Lagoon
