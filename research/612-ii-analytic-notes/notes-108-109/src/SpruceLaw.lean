import BriarPressure
namespace E612.Spruce
open HalfCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r d t M p q h f g s z k D X B A E J : Int} {a u v w : Seq} {i j n : Nat}

def need (v : Seq) (i : Nat) := max 0 (v i)
def cash (v : Seq) (i : Nat) := max 0 (-v i)
def due (v : Seq) (i : Nat) := min (need v (i+1)) (cash v i+cash v (i+2))
def hole (v : Seq) (i : Nat) := need v (i+1)-due v i
def send (v : Seq) (i : Nat) := max 0 (due v i-cash v i)
def last (v : Seq) (i : Nat) := max 0 (due v (i+2)-cash v (i+2)+send v i)
def first (v : Seq) (i : Nat) := due v (i+2)-last v i
def rest (v : Seq) (i : Nat) := cash v (i+4)-last v i-first v (i+2)

structure Law (r : Int) (a u v : Seq) (n : Nat) : Prop where
  pv : per n v
  rises : ∀ i, 0<v i → r*u i<a i
  near : ∀ i, u (i+1)*v i+u i*v (i+1)≤0

theorem origin (b : Scalar r d n a u) : Law r a u (bal r a u) n := by
  refine ⟨?_,?_,?_⟩
  · intro i;unfold bal;rw [b.pa,b.pu]
  · intro i;unfold bal;omega
  intro i; have :=b.pair i
  unfold bal;grind

theorem small (v : Seq) (i : Nat) :
    0≤send v i ∧ send v i≤cash v (i+2) ∧
    0≤last v i ∧ last v i≤due v (i+2) ∧ 0≤first v i ∧
    0≤hole v i ∧ 0≤due v i := by
  unfold first last send hole due need cash
  omega

theorem simpleHole (v : Seq) (i : Nat) :
    hole v i=max 0 (v (i+1)-cash v i-cash v (i+2)) := by
  unfold hole due need cash;omega

theorem fraction (hq : 0<q) (hp : 0≤p) (hk : 0<k) (hh : 0<h)
    (A₀ : A≤X) (d₀ : 0≤D) (e₀ : 0≤E)
    (a₀ : k≤A-X+B) (b₀ : h*A≤D*X) (c₀ : h*B≤q*X)
    (e : p*B≤q*E) : 0<D+q-h ∧ p*k≤(D+q-h)*E := by
  have w : k≤B:=by omega
  have bx : 0<X := by
    have := Int.mul_pos hh (show 0<B by omega)
    by_cases j : X≤0
    · have :=Int.mul_nonneg (show 0≤q by omega) (show 0≤ -X by omega);grind
    omega
  have pos : 0<D+q-h := by
    have :=Int.mul_pos hh hk
    have :=Int.mul_le_mul_of_nonneg_left a₀ (show 0≤h by omega)
    by_cases g : D+q-h≤0
    · have :=Int.mul_nonneg (show 0≤h-D-q by omega) (show 0≤X by omega);grind
    omega
  refine ⟨pos,?_⟩
  have kl : q*k≤(D+q-h)*B := by
    by_cases m : h≤D
    · have :=Int.mul_nonneg (show 0≤D-h by omega) (show 0≤B by omega)
      have :=Int.mul_le_mul_of_nonneg_left w (show 0≤q by omega);grind
    have :=Int.mul_le_mul_of_nonneg_left a₀ (show 0≤h by omega)
    have u : h*(h-D)*B≤q*(h*(B-k)) := by
      have :=Int.mul_le_mul_of_nonneg_left c₀ (show 0≤h-D by omega)
      have :=Int.mul_le_mul_of_nonneg_left (show (h-D)*X≤h*(B-k) by grind) (show 0≤q by omega)
      grind
    by_cases y : (D+q-h)*B<q*k
    · have :=Int.mul_pos hh (show 0<q*k-(D+q-h)*B by omega);grind
    omega
  have :=Int.mul_le_mul_of_nonneg_left kl hp
  have :=Int.mul_le_mul_of_nonneg_left e (show 0≤D+q-h by omega)
  by_cases y : (D+q-h)*E<p*k
  · have :=Int.mul_pos hq (show 0<p*k-(D+q-h)*E by omega);grind
  omega

end E612.Spruce
