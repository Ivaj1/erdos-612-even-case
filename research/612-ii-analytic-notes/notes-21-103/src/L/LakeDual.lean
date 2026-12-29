import LakeChain
import ShoreRule
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

def types (p q w : Int) := 1≤p ∧ 14≤q ∧ 1≤w ∧ p+q+w≤26
def eligible (r A B p q w : Int) :=
  types p q w ∧ Shore.fit r q A (B+q-p) p ∧ Shore.fit r q (B+q-p) A w
def supports (r A B a b d : Int) : Prop :=
  0≤b ∧ 0≤10*a+b ∧
  ∀ p q w, eligible r A B p q w → d*(27-p-q-w)≤a*(q-w)+b*(q-p)
def bound (r A B C D k : Int) :=
  ∀ a b d, supports r A B a b d → d*k≤a*(A-C)+b*(D-B)

theorem gate (s : Stage r A B C D p q w k N) (g : p+q+w≤26) :
    eligible r A B p q w := by
  obtain ⟨y,z,R,u,h,n,t,f,_⟩ := s.step
  have := first s;have := u.left
  unfold eligible;rw [show B+q-p=z by omega]
  exact ⟨by unfold types;omega,Shore.own u,Shore.own (invert u)⟩

theorem balance (s : Stage r A B C D p q w k N) :
    (10*(q-p)-(q-w))*k≤(10*(D-B)-(A-C))*(27-p-q-w) := by
  obtain ⟨f,g,h⟩ := priceLimit s
  have := first s
  have := Int.mul_le_mul_of_nonneg_right g (show 0≤27-p-q-w by omega)
  have := Int.mul_nonneg h (show 0≤27-p-q-w-k by omega)
  grind

theorem chargeStage (s : Stage r A B C D p q w k N) : bound r A B C D k := by
  intro a b d f
  have l := first s
  have z := s.debit
  have := order s
  by_cases g : p+q+w≤26
  · have := Int.mul_le_mul_of_nonneg_left (ratio s).1 f.2.1
    have := Int.mul_le_mul_of_nonneg_left (balance s) f.1
    have := Int.mul_le_mul_of_nonneg_right (f.2.2 p q w (gate s g)) z
    apply Int.le_of_mul_le_mul_right _ (show 0<10*(27-p-q-w) by omega)
    grind
  have := Int.mul_nonneg f.2.1 (show 0≤A-C by omega)
  have := Int.mul_nonneg f.1 (show 0≤10*(D-B)-(A-C) by omega)
  rw [show k=0 by omega,Int.mul_zero];grind

theorem merge (s : bound r A B X Y k) (t : bound r X Y C D h)
    (inc : ∀ p q w, eligible r X Y p q w → eligible r A B p q w) :
    bound r A B C D (k+h) := by
  intro a b d f
  have := s a b d f
  have := t a b d ⟨f.1,f.2.1,fun p q w g => f.2.2 p q w (inc p q w g)⟩
  grind
end E612.Lake
