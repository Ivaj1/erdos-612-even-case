import SeaSection
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

def live (ρ l h y z : Rat) (p q w : Int) :=
  left ρ l y p q ∧ left ρ z h w q ∧
  ((q:Rat)-p-w)*l≤p*((2*(q:Rat)-27)*ρ) ∧ ((q:Rat)-p-w)*z≤w*((2*(q:Rat)-27)*ρ)

theorem rectangle (g : Kind p q w) (a : left ρ ξ η p q) (b : left ρ η ξ w q) :
    ((q:Rat)-p-w)*ξ≤p*((2*(q:Rat)-27)*ρ) := by
  have ee:=Rat.intCast_le_intCast.mpr g.hp
  have ff:=Rat.intCast_le_intCast.mpr g.hw
  have gg:=Rat.intCast_le_intCast.mpr g.hq
  unfold left at *
  have :=Rat.mul_le_mul_of_nonneg_left a (show 0≤(q:Rat)-w by have :=factRat g;grind)
  have :=Rat.mul_le_mul_of_nonneg_left b (show 0≤(p:Rat) by grind)
  apply Rat.le_of_mul_le_mul_left _ (show 0<(q:Rat) by grind)
  grind

theorem inBox (s : Arc ρ ξ η α β τ p q w) (u : e≤α) (v : ξ≤f) :
    live ρ e f η β p q w := by
  obtain ⟨a,b,c,_⟩:=motion s
  have g:=s.shape
  have d : 0≤(q:Rat)-p-w := by
    have :=Rat.intCast_le_intCast.mpr (show 0≤q-p-w by have :=g.hq;have :=g.loss;omega)
    grind
  have m:=rectangle g s.start (smaller (reverseKind g) s.finish b a)
  have n:=rectangle (reverseKind g) s.finish (smaller g s.start a b)
  refine ⟨smaller g s.start (by grind) (by grind),
    smaller (reverseKind g) s.finish (by grind) (by grind),?_,by grind⟩
  have :=Rat.mul_le_mul_of_nonneg_left (show e≤ξ by grind) d
  grind

structure Offer (ρ e f i j μ : Rat) (G : Rat → Rat) : Prop where
  free : ∀ y z : Rat, i≤y → y≤z → z≤j → 0≤G z-G y ∧ -10*μ*(z-y)≤G z-G y
  pay : ∀ (p q w : Int) (y z : Rat), Kind p q w → i≤y → y≤z → z≤j →
    live ρ e f y z p q w →
    (27-(p:Rat)-q-w-μ*((q:Rat)-w))*(z-y)≤((q:Rat)-p)*(G z-G y)

variable {G : Rat → Rat}
theorem atArc (r : Offer ρ e f i j μ G)
    (s : Arc ρ ξ η α β τ p q w) (u : e≤α) (v : ξ≤f) (t : i≤η) (w0 : β≤j) :
    (27-(p:Rat)-q-w)*τ≤μ*(ξ-α)+G β-G η := by
  obtain ⟨a,b,c,_⟩:=motion s
  have h:=r.pay _ _ _ _ _ s.shape t b w0 (inBox s u v)
  rw [s.up] at h
  rw [s.down]
  apply Rat.le_of_mul_le_mul_left _ (factRat s.shape).2.1;grind

theorem atFlow (r : Offer ρ e f i j μ G)
    (s : Flow ρ ξ η α β κ) (u : e≤α) (v : ξ≤f) (t : i≤η) (w0 : β≤j) :
    κ≤μ*(ξ-α)+G β-G η := by
  induction s with
  | @free x y z w a b c =>
    have g:=r.free y w t (by grind) w0
    by_cases h : 0≤μ
    · have :=Rat.mul_nonneg h (by grind : 0≤x-z);grind
    have :=Rat.mul_le_mul_of_nonneg_left b (show 0≤ -μ by grind);grind
  | take a => exact atArc r a u v t w0
  | join a b ih jh =>
    have :=envelope a;have :=envelope b
    have :=ih (by grind) v t (by grind)
    have :=jh u (by grind) (by grind) w0
    grind
end E612.Sea
