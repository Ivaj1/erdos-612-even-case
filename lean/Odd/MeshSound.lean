import Odd.MeshCheck

/-! Reflection from natural-number checks to the integer interpolation
inequalities. The table and every incoming cutoff are untrusted data. -/
namespace E612.Odd.Mesh
open Grid
variable {p : Params} {T : Data p} {i j l u w b f : ℤ}

def Params.Regular (p : Params) : Prop :=
  0 < p.n ∧ p.h*p.n ≤ 3*p.t*3*p.rank+3*p.h

def Data.P (T : Data p) (i j : ℤ) := (T.v (i%p.n).toNat (j%p.n).toNat : ℤ)
def Data.G (T : Data p) (i j u : ℤ) := (T.g i.toNat j.toNat u.toNat : ℤ)
def ix (p : Params) (j l : ℤ) := (p.n:ℤ)-1-j-l/2-l%2

def allowed (p : Params) (a b z : ℤ) : Prop :=
  3*p.t*a ≤ 2*p.n*b ∨
    (3*(p.t:ℤ)*3*p.rank+3*p.h)*a ≤ 2*p.n*b*3*p.rank+p.h*p.n*z

def feasible (p : Params) (j l u w : ℤ) :=
  allowed p j w 1 ∧ (u = p.cap ∨
    allowed p (ix p j l*w+j*u+l%2*min u w) (u*w) (w+u))

theorem Data.G_bounds (T : Data p) (i j u : ℤ) :
    0 ≤ T.G i j u ∧ T.G i j u ≤ p.budget := by
  unfold G g; omega

theorem Data.P_bounds (T : Data p) (i j : ℤ) :
    0 ≤ T.P i j ∧ T.P i j ≤ 65535 := by
  unfold P v Mesh.read; omega

theorem Data.P_eq (T : Data p) (a b : ℕ) : T.P a b = T.v a b := by
  unfold P v
  rw [← Int.natCast_emod,← Int.natCast_emod]
  simp only [Int.toNat_natCast,Nat.mod_mod]

def Data.GridOK (T : Data p) := ∀ {a b : ℕ}, a < p.n → b < p.n →
    T.v a b = T.v b (2*p.n-a-b) ∧ p.low+T.v a b ≤ p.den+T.v a (b+1)

theorem Data.Checked.grid (h : T.Checked) {a b : ℕ} (ha : a < p.n) (hb : b < p.n) :
    T.v a b = T.v b (2*p.n-a-b) ∧ p.low+T.v a b ≤ p.den+T.v a (b+1) := by
  have row := h b hb
  rw [Data.row,Bool.and_eq_true] at row
  have item := atIndex row.1 ha
  simpa only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] using item

theorem Data.GridOK.cyclic (h : T.GridOK) (hp : p.Regular) (i j : ℤ) :
    T.P i j = T.P j (p.n-i-j) := by
  have hn : (0:ℤ) < p.n := by exact_mod_cast hp.1
  have hi := Grid.rem hn i
  have hj := Grid.rem hn j
  let a := (i%p.n).toNat
  let b := (j%p.n).toNat
  have ha : a < p.n := by unfold a; omega
  have hb : b < p.n := by unfold b; omega
  have eq := (h ha hb).1
  have aux : ((2*p.n-a-b:ℕ):ℤ) % p.n = ((p.n:ℤ)-i-j)%p.n := by
    rw [show ((2*p.n-a-b:ℕ):ℤ) = 2*p.n-i%p.n-j%p.n by unfold a b; omega]
    rw [Int.sub_emod_emod, ← Int.emod_sub_emod,Int.sub_emod_emod, Int.emod_sub_emod,
      show 2*(p.n:ℤ)-i-j=(p.n:ℤ)-i-j+p.n by ring,Int.add_emod_right]
  have hv : T.v b (2*p.n-a-b) = T.v b (((p.n:ℤ)-i-j)%p.n).toNat := by
    rw [← aux,← Int.natCast_emod]
    simp only [Data.v,Int.toNat_natCast,Nat.mod_mod]
  exact congrArg Nat.cast (eq.trans hv)

theorem Data.GridOK.grad (h : T.GridOK) (hp : p.Regular) (a b : ℕ) :
    p.low + T.v a b ≤ p.den + T.v a (b+1) := by
  have e := (h (Nat.mod_lt a hp.1) (Nat.mod_lt b hp.1)).2
  unfold Data.v at e ⊢
  rwa [Nat.mod_mod,Nat.mod_mod,Nat.mod_add_mod] at e

theorem Data.GridOK.gradient (h : T.GridOK) (hp : p.Regular) (j l : ℤ) :
    (p.low:ℤ) ≤ p.den + slope T.P j l := by
  let a := j+l%2
  let b := l/2
  have hn : (0:ℤ) < p.n := by exact_mod_cast hp.1
  have r := Grid.rem hn b
  have v := h.grad hp (a%p.n).toNat (b%p.n).toNat
  have he : T.P a (b+1) = T.v (a%p.n).toNat ((b%p.n).toNat+1) := by
    unfold Data.P
    rw [← Int.emod_add_emod b,show b%p.n + 1 = ((b%p.n).toNat+1:ℕ) by omega,← Int.natCast_emod]
    simp only [Data.v,Int.toNat_natCast,Nat.mod_mod]
  change (p.low:ℤ) ≤ p.den + (T.P a (b+1) - T.P a b)
  rw [he]; unfold Data.P; omega

theorem Data.GridOK.rise_eq (h : T.GridOK) (hp : p.Regular) (j l : ℕ) :
    (T.rise j l : ℤ) = p.den + slope T.P j l := by
  have := h.grad hp (j+l%2) (l/2)
  unfold rise Grid.slope
  rw [show (j:ℤ)+l%2 = ((j+l%2:ℕ):ℤ) by omega,
    show (l:ℤ)/2+1 = ((l/2+1:ℕ):ℤ) by omega,show (l:ℤ)/2 = ((l/2:ℕ):ℤ) by omega,
    Data.P_eq,Data.P_eq]
  omega

theorem ok_iff (p : Params) (a b z : ℕ) :
    ok p a b z = true ↔ allowed p a b z := by
  simp only [ok,Bool.or_eq_true,Nat.ble_eq,allowed]; norm_cast

theorem pair_iff {a d y x : ℕ} (hd : d < width p a) :
    pair p a d y x = true ↔
      allowed p (ix p a d*x+(a:ℤ)*y+(d:ℤ)%2*min (y:ℤ) x) ((y:ℤ)*x) (x+(y:ℤ)) := by
  unfold width at hd
  have e : (src p a d:ℤ) = ix p a d := by
    unfold src ix; omega
  unfold pair
  rw [ok_iff,Int.natCast_add,Int.natCast_mul,Int.natCast_add,Int.natCast_add,
    Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.natCast_emod,e]
  rw [show ((x-(x-y):ℕ):ℤ) = min (y:ℤ) x by omega]
  rfl

theorem pair_mono (hp : p.Regular) {q : ℤ} (hi : 1 ≤ ix p j l)
    (hu : 1 ≤ u) (huq : u ≤ q) (hw : 1 ≤ w)
    (he : allowed p (ix p j l*w+j*u+l%2*min u w) (u*w) (w+u)) :
    allowed p (ix p j l*w+j*q+l%2*min q w) (q*w) (w+q) := by
  have hmin : u * min q w ≤ q * min u w := by
    by_cases small : u ≤ w
    · rw [min_eq_left small,mul_comm q]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by omega)
    rw [min_eq_right (by omega : w ≤ u),min_eq_right (by omega : w ≤ q)]
    exact mul_le_mul_of_nonneg_right huq (by omega)
  have first := mul_le_mul_of_nonneg_right hi
    (mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ q-u by omega))
  have last := mul_le_mul_of_nonneg_left hmin (show 0 ≤ l%2 by omega)
  have diff : u*(ix p j l*w+j*q+l%2*min q w) + w*(q-u) ≤
      q*(ix p j l*w+j*u+l%2*min u w) := by linarith only [first,last]
  have reg : (p.h:ℤ)*p.n ≤ 3*(p.t:ℤ)*3*p.rank+3*p.h := by exact_mod_cast hp.2
  have nn := mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ q-u by omega)
  rcases he with he|he
  · left
    apply le_of_mul_le_mul_left _ (show 0 < u by omega)
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ q by omega),
      mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right nn) diff) (show 0 ≤ 3*(p.t:ℤ) by positivity)]
  · right
    apply le_of_mul_le_mul_left _ (show 0 < u by omega)
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ q by omega),
      mul_le_mul_of_nonneg_left diff (show 0 ≤ 3*(p.t:ℤ)*3*p.rank+3*p.h by positivity),
      mul_le_mul_of_nonneg_right reg nn]

end E612.Odd.Mesh
