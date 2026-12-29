import SeaFlow
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

def reduc (x : Int) := (x:Rat)-3
def level (r : Int) := (r:Rat)+2

theorem portion (hr : 0<e) (ha : 0≤i) (hb : i≤e) :
    0≤i/e ∧ i/e≤1 ∧ e*(i/e)=i := by
  have :=Rat.div_mul_cancel (a:=i) (b:=e) (by grind)
  refine ⟨?_,?_,by grind⟩
  · apply Rat.le_of_mul_le_mul_left _ hr;grind
  · apply Rat.le_of_mul_le_mul_left _ hr;grind

theorem subArc (s : Step r L x y z R p q w) (g : Kind p q w)
    (ht : 0≤τ) (h1 : τ≤1) (a : ξ=reduc x-((q:Rat)-w)*τ)
    (b : η=reduc L+((q:Rat)-p)*τ) (d : η≤ξ) :
    Arc (level r) (reduc x) (reduc L) ξ η τ p q w := by
  refine ⟨g,ht,leftPay s g.hq,?_,by grind,by grind,d⟩
  have ww:=factRat g
  have :=Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt ww.1)
  have :=Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt ww.2.1)
  have u:=congrArg (fun t : Int => (t:Rat)) s.right
  have v:=congrArg (fun t : Int => (t:Rat)) s.left
  unfold reduc at a b
  exact smaller (reverseKind g) (leftPay (flip s) g.hq) (by grind) (by grind)

theorem residual (s : Stage r A B C D p q w k N) :
    k*(10*(q-p)-(q-w))≤(27-p-q-w)*(10*(D-B)-(A-C)) := by
  obtain ⟨_,i,j⟩:=priceLimit s
  have :=Lake.first s
  have := Int.mul_le_mul_of_nonneg_right i (show 0≤27-p-q-w by omega)
  have := Int.mul_nonneg j (show 0≤27-p-q-w-k by omega)
  grind

theorem fractionBound (s : Stage r A B C D p q w k N) (d : 0<k) :
    ∃ τ : Rat, 0≤τ ∧ τ≤1 ∧ (27-(p:Rat)-q-w)*τ=k ∧
    ((q:Rat)-w)*τ≤(A:Rat)-C ∧ ((q:Rat)-p)*τ≤(D:Rat)-B ∧
    (A:Rat)-C-((q:Rat)-w)*τ ≤ 10*((D:Rat)-B-((q:Rat)-p)*τ) := by
  have :=Lake.first s
  let v : Rat:=27-(p:Rat)-q-w
  have e : 0<v := by
    have :=Rat.intCast_lt_intCast.mpr (by omega : 0<27-p-q-w)
    unfold v;grind
  have g : (k:Rat)≤v := by
    have :=Rat.intCast_le_intCast.mpr (by omega : k≤27-p-q-w)
    unfold v;grind
  obtain ⟨i,j,h⟩:=portion e (by have :=Rat.intCast_lt_intCast.mpr d;grind) g
  refine ⟨_,i,j,h,?_,?_,?_⟩
  · have :=Rat.intCast_le_intCast.mpr (ratio s).1
    apply Rat.le_of_mul_le_mul_left _ e
    unfold v at *;grind
  · have :=Rat.intCast_le_intCast.mpr (ratio s).2
    apply Rat.le_of_mul_le_mul_left _ e
    unfold v at *;grind
  · have :=Rat.intCast_le_intCast.mpr (residual s)
    apply Rat.le_of_mul_le_mul_left _ e
    have :=congrArg (fun z => z*(10*((q:Rat)-p)-((q:Rat)-w))) h
    unfold v at *;grind
end E612.Sea
