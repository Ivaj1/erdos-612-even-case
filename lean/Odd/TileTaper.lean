import Odd.TileSector

/-! Test an affine rank correction whose slope fades towards a median.
The third centred coordinate is minus the sum of the first two.
Only one orientation and its boundary are constrained. -/
namespace E612.Odd.Sector.Taper
open Port
set_option maxHeartbeats 4800000

def signed (H t : ℕ) (a b : Letter) :=
  let x := (a.1:ℤ) - ↑(H*t)
  let y := (b.1:ℤ) - ↑(H*t)
  (y-x)*(2*x+y)*(2*y+x)

def gap (H t : ℕ) (a b : Letter) :=
  let x := (a.1:ℤ) - ↑(H*t)
  let y := (b.1:ℤ) - ↑(H*t)
  min (y-x).natAbs (min (2*x+y).natAbs (2*y+x).natAbs)

def Follows (H t L : ℕ) (P : Family) (f : ℕ → ℝ) :=
  ∀ r, L≤r → r≤H → ∀ a b, 0 ≤ signed H t a b →
    flux P r a b = flux P 53 a b + ((r:ℝ)-53)*f (gap H t a b)

/-- The first increment bounds every secant slope. This allows clipping
at an arbitrary height, including between consecutive integer arguments. -/
def Shape (f : ℕ → ℝ) := f 0=0 ∧ ∀ i j : ℕ, i≤j →
    0 ≤ f j - f i ∧ f j - f i ≤ ((j:ℝ)-i) * f 1

def term (exactMode : Bool) (r i j : ℕ) : ℤ :=
  let v := ((r:ℤ)-53)*(i-(j:ℤ))
  if exactMode then v else min 0 v

def model (exactMode : Bool) (f : ℕ → ℝ) :=
  if exactMode then ∀ i, f i = i * f 1 else Shape f

theorem estimate {f : ℕ → ℝ} {exactMode : Bool} (m : model exactMode f) (r i j : ℕ) :
    (term exactMode r i j : ℝ)*f 1 ≤ ((r:ℝ)-53)*(f i - f j) := by
  cases exactMode
  · change Shape f at m
    have c := m.2 0 1 (by decide)
    have pos : 0 ≤ f 1 := by linarith only [c.1,m.1]
    let v := (term false r i j : ℝ)
    have low : v≤0 := by unfold v term;exact_mod_cast (min_le_left (0:ℤ) _)
    have cap : v≤((r:ℝ)-53)*((i:ℝ)-j) := by
      unfold v term
      push_cast
      exact min_le_right _ _
    have z := mul_nonpos_of_nonpos_of_nonneg low pos
    have e := mul_le_mul_of_nonneg_right cap pos
    change v*f 1 ≤ _
    rcases le_total i j with h|h
    · obtain ⟨u,w⟩ := m.2 i j h
      rcases le_total (r:ℝ) 53 with t|t
      · exact z.trans (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      linarith only [e,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr t)]
    obtain ⟨u,w⟩ := m.2 j i h
    rcases le_total (r:ℝ) 53 with t|t
    · linarith only [e,mul_le_mul_of_nonpos_left w (sub_nonpos.mpr t)]
    exact z.trans (mul_nonneg (sub_nonneg.mpr t) u)
  · change ∀ i, f i = i * f 1 at m
    simp only [term,↓reduceIte,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
    rw [m i,m j]
    exact le_of_eq (by ring)

def passes (H t : ℕ) : Letter → Letter → List Port.Step → Bool
  | a,b,[] => decide (0 ≤ signed H t a b)
  | a,b,(_,c)::l => decide (0 ≤ signed H t a b) && passes H t b c l

def sum (H t : ℕ) (exactMode : Bool) : Letter → Letter → List Port.Step → ℤ
  | _,_,[] => 0
  | a,b,(r,c)::l => term exactMode r (gap H t a b) (gap H t b c) + sum H t exactMode b c l

def test (H t L : ℕ) (exactMode : Bool) (a : Letter) (l : List Port.Step) (M S : ℤ) :=
  walk L H t a a l && passes H t a a l &&
    decide ((mass a l:ℤ)-↑(H*t*l.length)=M) && decide (sum H t exactMode a a l=S)

variable {H t L : ℕ} {P : Family} {f : ℕ → ℝ} {exactMode : Bool}
theorem chain (h : ∀ r, L≤r → r≤H → Port.Good H r t (P r))
    (form : Follows H t L P f) (m : model exactMode f)
    (a b : Letter) (l : List Port.Step) (ok : walk L H t a b l=true) (yes : passes H t a b l=true) :
    flux P 53 a b + (sum H t exactMode a b l:ℝ)*f 1 + 2*↑(H*t*l.length) ≤ 2*(mass b l:ℝ) := by
  induction l generalizing a b with
  | nil =>
    rw [walk,decide_eq_true_eq] at ok
    simp [ok,flux,sum,mass]
  | cons e l ih =>
    obtain ⟨r,c⟩ := e
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [passes,Bool.and_eq_true,decide_eq_true_eq] at yes
    have tag : 0 ≤ signed H t b c := by
      have y := yes.2
      cases l <;> simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at y <;> tauto
    obtain ⟨rl,rh,i,j⟩ := Port.check ok.1
    have g := h r rl rh _ _ _ i
    have k := h r rl rh _ _ _ j
    have pay : flux P r a b + 2*↑(H*t) ≤ flux P r b c + 2*(b.1:ℝ) := by
      unfold Port.Pays at g k
      unfold flux
      linarith only [g,k]
    rw [form _ rl rh _ _ yes.1,form _ rl rh _ _ tag] at pay
    have tail := ih b c ok.2 yes.2
    rw [sum,mass,List.length_cons,Nat.mul_succ,Int.cast_add,Nat.cast_add,Nat.cast_add]
    linarith only [tail,pay,estimate m r (gap H t a b) (gap H t b c)]

theorem bound {a : Letter} {l : List Port.Step} {M S : ℤ}
    (h : ∀ r, L≤r → r≤H → Port.Good H r t (P r))
    (form : Follows H t L P f) (m : model exactMode f)
    (sample : test H t L exactMode a l M S = true) :
    (S:ℝ)*f 1 ≤ 2*M := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at sample
  obtain ⟨⟨⟨go,sg⟩,mass'⟩,cost⟩ := sample
  have s := chain h form m a a l go sg
  rw [cost,show flux P 53 a a=0 by unfold flux;ring] at s
  have eq : (mass a l:ℝ)-↑(H*t*l.length)=(M:ℝ) := by exact_mod_cast mass'
  linarith only [eq,s]

end E612.Odd.Sector.Taper
