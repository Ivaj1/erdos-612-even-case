import Insert

/-!
An entire run with constant central width. Its signed displacement
intervals tile one segment. No single profile of the third note pays
even this one run. The actual endpoint reserves are sufficient.
-/
namespace E612.Plateau
open Seams Contacts Adaptive
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

def steps (r : Int) : Nat := ((r-2)/16).toNat
def a (n j : Nat) := 12*((n:Int)-j)+1
def b (j : Nat) := 12*(j:Int)+1
def y (r : Int) (n : Nat) := 27*r-12*(n:Int)-8
def d (r : Int) := 27*r-9

variable {r P W : Int} {n j : Nat}

theorem limits (hr : 119≤r) (h : n=steps r) :
    7≤n ∧ 16*(n:Int)+2≤r ∧ r≤16*(n:Int)+17 := by
  unfold steps at h; omega

theorem tile (hr : 119≤r) (h : n=steps r) (u : j<n) :
    Step r (b j) (a n j) (y r n) (b (j+1)) (a n (j+1)) 3 15 3 ∧
    189*r-90<10*y r n ∧ 56*r+56≤3*y r n ∧
    a n (j+1)-b (j+1)=a n j-b j-24 := by
  have := limits hr h
  unfold a b y
  refine ⟨?_,by omega,by omega,by omega⟩
  constructor <;> try unfold lit
  all_goals omega

theorem exactTile (hr : 119≤r) (h : n=steps r) (u : j<n) (l : 1≤P) (v : 1≤W) :
    ∃ i k t, Count (a n j) 3 i ∧ Count (y r n) 15 k ∧ Count (b (j+1)) 3 t ∧
    test r (b j) (a n j) (y r n) P 3 15 i ∧
    test r (a n j) (y r n) (b (j+1)) 3 15 3 k ∧
    test r (y r n) (b (j+1)) (a n (j+1)) 15 3 W t := by
  have := limits hr h
  let i := 4*((n:Int)-j)+1
  let t := 4*(j:Int)+5
  let k := (y r n+14)/15
  have xi : Count (a n j) 3 i := by unfold Count a i; omega
  have zt : Count (b (j+1)) 3 t := by unfold Count b t; omega
  have yk : Count (y r n) 15 k := by unfold Count k y; omega
  have lm : b j≤r*P := by
    have := Int.mul_le_mul_of_nonneg_left l (show 0≤r by omega)
    unfold b; omega
  have rm : a n (j+1)≤r*W := by
    have := Int.mul_le_mul_of_nonneg_left v (show 0≤r by omega)
    unfold a; omega
  refine ⟨i,k,t,xi,yk,zt,?_⟩
  apply (criterion r (b j) (a n j) (y r n) (b (j+1)) (a n (j+1)) P 3 15 3 W
    (3*r-6) i k t (by decide) (by decide) (by decide) (by unfold a b y; omega)
    xi yk zt (by omega) (by omega) (by omega) lm rm).mpr
  unfold sides a b t i; omega

-- At either end the two outside widths are 1 and 2d. The two copies
-- of 2d are adjacent in the cyclic word.
theorem ends (hr : 119≤r) (h : n=steps r) :
    let p := d r + 1 + a n 0
    let q := 3*d r + 1
    Count 1 p 1 ∧ Count (2*d r) q 1 ∧
    test r (2*d r) 1 (a n 0) q p 3 1 ∧
    test r 1 (2*d r) (2*d r) p q q 1 ∧
    ¬lit r (2*d r) 1 ∧ ¬lit r 1 (2*d r) := by
  dsimp only
  have := limits hr h
  have := Int.mul_le_mul_of_nonneg_right (show 1≤2*r-1 by omega) (show 0≤3*d r+1 by unfold d; omega)
  have := Int.mul_le_mul_of_nonneg_right (show 1≤2*r-1 by omega) (show 0≤d r+1+a n 0 by unfold a d; omega)
  unfold Count test lit
  simp only [a,d] at *
  omega

theorem paid (hr : 119≤r) (h : n=steps r) :
    0≤r*Bands.slack r (a n 0) (b 0) + 12*(n:Int)*cost r 3 15 3 +
       r*Bands.slack r (b n) (a n n) := by
  have := limits hr h
  have t : 48*(n:Int)≤Bands.slack r (a n 0) (b 0) ∧
      48*(n:Int)≤Bands.slack r (b n) (a n n) := by
    unfold Bands.slack room2 a b
    omega
  have := Int.mul_le_mul_of_nonneg_left t.1 (show 0≤r by omega)
  have := Int.mul_le_mul_of_nonneg_left t.2 (show 0≤r by omega)
  have := Seams.nn (show 0≤r-3 by omega) (show 0≤(n:Int) by omega)
  unfold cost; grind

variable {f : Int → Rat} {C : Rat}
def pays (f : Int → Rat) (n : Nat) :=
  ∀ j, j<n → 6≤f (a n j-b j)-f (a n (j+1)-b (j+1))

theorem cumulative (u : pays f n) (k : Nat) (hk : k≤n) :
    6*(k:Rat)≤f (a n 0-b 0)-f (a n k-b k) := by
  induction k with
  | zero => grind
  | succ k ih =>
    have := ih (by omega)
    have := u k (by omega)
    grind

theorem no_profile (g : Profile r f C) : ¬pays f (steps r) := by
  intro u
  have h := cumulative u _ (Nat.le_refl _)
  have := g.size (a (steps r) 0-b 0)
  have := g.size (a (steps r) (steps r)-b (steps r))
  have := Rat.intCast_le_intCast.mpr (limits g.hr rfl).2.2
  have := Rat.intCast_le_intCast.mpr g.hr
  have low : (r:Rat)≤7*C := by grind
  have := Rat.mul_le_mul_of_nonneg_left low (show 0≤3*(r:Rat)-1 by grind)
  have := g.budget
  grind
end E612.Plateau
