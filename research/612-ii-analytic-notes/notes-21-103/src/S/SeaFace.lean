import SeaResidual
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def wall (r x L : Int) : Prop :=
  r≤L ∧ 2*x≤15*r ∧ 21*r<2*(x+4*L) ∧ 25*r-130<2*(x+4*L)

def fence (r x L : Int) : Prop :=
  wall r x L ∧ 2*(3*r-6+x)<13*(L+6)

theorem propagate (s : Stage r A B C D p q w k N) (g : wall r A B) :
    wall r C D ∧ (fence r A B → fence r C D) := by
  have :=(limit4 s g.1 g.2.1).1
  have :=Lake.order s;have :=s.debit
  unfold fence wall at *;omega

theorem upperClip (s : Step r L x y z R p q w) (g : p+q+w≤26) :
    0<(2*q-27)*r+9-q ∧ 0<q-p-w ∧
    (q-p-w)*x≤p*((2*q-27)*r+9-q) ∧
    (q-p-w)*z≤w*((2*q-27)*r+9-q) ∧
    (∀ a b c e : Int, 0≤a → 0≤b → a*p+b*w≤c → e≤q-p-w →
        e*(a*x+b*z)≤c*((2*q-27)*r+9-q)) := by
  have :=(lowTotal s (by omega)).1
  have hp:=s.hp;have hw:=s.hw;have hr:=s.hr;have hx:=s.hx;have hz:=s.hz
  have h : 0<(2*q-27)*r+9-q := by
    have :=Int.mul_nonneg (by omega : 0≤2*q-28) (by omega : 0≤r);grind
  have u:=Tide.clip s g
  have v : (q-p-w)*z≤w*((2*q-27)*r+9-q) := by
    rw [show q-p-w=q-w-p by omega];exact Tide.clip (flip s) (by omega)
  refine ⟨h,by omega,u,v,?_⟩
  intro a b c e f i j l
  have :=Int.mul_le_mul_of_nonneg_left u f
  have :=Int.mul_le_mul_of_nonneg_left v i
  have :=Int.mul_le_mul_of_nonneg_right j (Int.le_of_lt h)
  have :=Int.mul_le_mul_of_nonneg_right l (Int.add_nonneg
    (Int.mul_nonneg f (Int.le_of_lt hx)) (Int.mul_nonneg i (Int.le_of_lt hz)))
  grind

theorem capR (s : Step r L x y z R p q w) (g : p+q+w≤26) :
    x+z≤(p+w)*r ∧ x≤p*r := by
  obtain ⟨a,b,c,d,_⟩:=upperClip s g
  have :=s.hp;have :=s.hw;have :=s.hr;have :=(lowTotal s (by omega)).1
  have e : (2*q-27)*r+9-q≤(q-p-w)*r := by
    have :=Int.mul_nonneg (by omega : 0≤27-p-q-w) (by omega : 0≤r);grind
  have :=Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt s.hp)
  have :=Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt s.hw)
  constructor <;> apply Int.le_of_mul_le_mul_left _ b <;> grind

theorem two (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : r≤L) : 2≤w := by
  have :=s.hw;have := s.left;have :=(lowTotal s (by omega)).1
  have :=strongRight s (by omega) g
  by_cases f : w=1
  · subst w;omega
  omega
end E612.Sea
