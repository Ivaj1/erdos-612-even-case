import Odd.CrossLocal
/-! The three lattice directions. Prices here are divided by 2r(r+1). -/
namespace E612.Odd.Cross.Strip
set_option maxHeartbeats 3200000
variable {G : ℕ → ℕ → ℚ} {x L z R p q w a : ℕ}

def cap (p q w : ℕ) :=
  85*((p-q)+(w-q))+43*((q-p)+(q-w))-63*min (q-p) (q-w)

structure Smooth (G : ℕ → ℕ → ℚ) : Prop where
  hor : ∀ {i j}, 0 < i → 0 < j →
    -43 ≤ 100*(G (i+1) j-G i j) ∧ 100*(G (i+1) j-G i j) ≤ 85
  ver : ∀ {i j}, 0 < i → 0 < j →
    -43 ≤ 100*(G i j-G i (j+1)) ∧ 100*(G i j-G i (j+1)) ≤ 85
  diag : ∀ {i j}, 0 < i → 0 < j → 100*(G i (j+1)-G (i+1) j) ≤ 23

variable (s : Smooth G)
include s

theorem Smooth.right (hx : 0 < x) (hL : 0 < L) (n : ℕ) :
    -(43:ℚ)*n ≤ 100*(G (x+n) L-G x L) ∧ 100*(G (x+n) L-G x L) ≤ 85*n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    have b := s.hor (show 0<x+k by omega) hL
    constructor <;> linarith

theorem Smooth.up (hx : 0 < x) (hL : 0 < L) (n : ℕ) :
    -(43:ℚ)*n ≤ 100*(G x L-G x (L+n)) ∧ 100*(G x L-G x (L+n)) ≤ 85*n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    have b := s.ver hx (show 0<L+k by omega)
    constructor <;> linarith

theorem Smooth.slant (hx : 0 < x) (hL : 0 < L) (n : ℕ) :
    100*(G x (L+n)-G (x+n) L) ≤ 23*n := by
  induction n generalizing L with
  | zero => simp
  | succ k ih =>
    rw [show L+(k+1)=L+1+k by omega,← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih (show 0<L+1 by omega),s.diag (show 0<x+k by omega) hL]

theorem Smooth.jump (live : 0 < L ∧ 0 < x ∧ 0 < z ∧ 0 < R)
    (le : L+q=z+p) (ri : R+q=x+w) :
    100*(G R z-G x L) ≤ cap p q w := by
  obtain ⟨hl,hx,hz,hr⟩ := live
  let n := min (q-p) (q-w)
  have ex : R+n+((q-w)-n)=x+(w-q) := by unfold n;omega
  have ez : L+n+((q-p)-n)=z+(p-q) := by unfold n;omega
  have t := s.slant hr hl n
  have b := (s.right (show 0<R+n by omega) hl ((q-w)-n)).1
  have c := (s.up hr (show 0<L+n by omega) ((q-p)-n)).1
  rw [ex] at b
  rw [ez] at c
  have eq : cap p q w = 85*((p-q)+(w-q))+43*(((q-p)-n)+((q-w)-n))+23*n := by
    unfold cap n
    omega
  rw [eq]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [b,c,t,(s.right hx hl (w-q)).2,(s.up hr hz (p-q)).2]

omit s in
theorem tail (hp : 0<p) (hq : 7≤q) (hw : 0<w)
    (big : 110≤p ∨ 37≤q ∨ 110≤w) :
    193*cap p q w+100*193*27+100*(q-9) ≤ 100*193*(p+q+w) := by
  unfold cap
  omega

/-- Reduced step. Its right hand side pays the worst applicable fee on
the entire block of ranks whose lower endpoint is a. -/
def Paid (G : ℕ → ℕ → ℚ) (a x L R z p q w : ℕ) :=
  (a:ℚ)*(G R z-G x L) + ((q-9:ℕ):ℚ) ≤ a*((p:ℚ)+q+w-27)

theorem Smooth.autoPaid (ha : 193 ≤ a) (hp : 0<p) (hq : 7≤q) (hw : 0<w)
    (live : 0 < L ∧ 0 < x ∧ 0 < z ∧ 0 < R)
    (le : L+q=z+p) (ri : R+q=x+w) (big : 110≤p ∨ 37≤q ∨ 110≤w) :
    Paid G a x L R z p q w := by
  have j := s.jump live le ri
  have c : 193*(cap p q w:ℚ)+100*193*27+100*((q-9:ℕ):ℚ) ≤ 100*193*((p:ℚ)+q+w) := by
    exact_mod_cast tail hp hq hw big
  have aa : (193:ℚ) ≤ a := by exact_mod_cast ha
  have f : 0 ≤ (p:ℚ)+q+w-27-(G R z-G x L) := by
    linarith only [c,j,Nat.cast_nonneg (α:=ℚ) (q-9)]
  unfold Paid
  linarith only [mul_le_mul_of_nonneg_right aa f,j,c]
end E612.Odd.Cross.Strip
