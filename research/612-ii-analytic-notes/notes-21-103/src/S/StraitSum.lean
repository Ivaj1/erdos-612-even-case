import StraitDomain
namespace E612.Strait
set_option maxHeartbeats 2400000
abbrev Mat := Nat → Nat → Rat
def tr (x : Mat) : Mat := fun i j => x j i
def mix (x y : Mat) (t : Rat) : Mat := fun i j => x i j + t*(y i j-x i j)
def add (x : Mat) (a b : Nat) (u : Rat) : Mat :=
  fun i j => x i j + if i=a ∧ j=b then u else 0
def sum (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | k+1 => sum k f+f k
def row (m : Nat) (w x : Mat) (i : Nat) := sum m (fun j => w i j*x i j)
def total (n m : Nat) (w x : Mat) := sum n (row m w x)
def one : Mat := fun _ _ => 1
def gain : Mat := fun i j => -((i:Rat)+(j:Rat))
variable {i j k l n m : Nat}

theorem trAdd (x : Mat) (a b : Nat) (u : Rat) :
    tr (add x a b u)=add (tr x) b a u := by
  funext i j;unfold tr add;grind

theorem affine_at (i j : Nat) : Linear mix (fun x => x i j) := by
  intro x y t;rfl

theorem affine_row (w : Mat) (m i : Nat) :
    Linear mix (fun x => row m w x i) := by
  intro x y t
  induction m with
  | zero => simp [row,sum] <;> grind
  | succ m ih => unfold row at *;simp only [sum] at *;unfold mix at *;grind

theorem affine_total (w : Mat) (n m : Nat) :
    Linear mix (total n m w) := by
  intro x y t
  induction n with
  | zero => simp [total,sum] <;> grind
  | succ n ih =>
    have e := affine_row w m n x y t
    unfold total at *;simp only [sum] at *;grind

theorem incr (m : Nat) (f g : Nat → Rat) (j : Nat) (b : Rat)
    (e : ∀ i, g i = f i + if i=j then b else 0) :
    sum m g=sum m f+if j<m then b else 0 := by
  induction m with
  | zero => simp [sum] <;> grind
  | succ m ih => simp only [sum,e,ih];grind

theorem rowAdd (w x : Mat) (i a b : Nat) (u : Rat) (v : b<m) :
    row m w (add x a b u) i = row m w x i + if i=a then w a b*u else 0 := by
  unfold row
  have t := incr m (fun j => w i j*x i j) (fun j => w i j*add x a b u i j)
    b (if i=a then w a b*u else 0) (by intro j;unfold add;grind)
  simpa only [ite_eq_left v] using t

theorem totalAdd (w x : Mat) (u : Rat) (a : i<n) (b : j<m) :
    total n m w (add x i j u) = total n m w x + w i j*u := by
  have t := incr n (row m w x) (row m w (add x i j u)) i (w i j*u)
    (fun z => rowAdd w x z i j u b)
  unfold total;simpa only [ite_eq_left a] using t

theorem plus (n : Nat) (f g : Nat → Rat) :
    sum n (fun i => f i + g i)=sum n f + sum n g := by
  induction n with
  | zero => simp [sum] <;> grind
  | succ n ih => simp only [sum];grind

theorem transpose (n m : Nat) (w x : Mat) :
    total m n (tr w) (tr x)=total n m w x := by
  induction n with
  | zero =>
    unfold total row; simp only [sum]
    induction m with
    | zero => rfl
    | succ m ih => rw [sum,ih];grind
  | succ n ih =>
    have v := plus m (row n (tr w) (tr x)) (fun j => w n j*x n j)
    unfold total row at *;simp only [sum] at *
    unfold tr at *;grind

theorem unpaid (x : Mat) (a : ∀ i, i<n → ∀ j, j<m → 0≤x i j) :
    total n m gain x ≤ 0 := by
  have f (i : Nat) (b : i<n) : row m gain x i ≤ 0 := by
    have e (k : Nat) (h : k≤m) : row k gain x i ≤ 0 := by
      induction k with
      | zero => simp [row,sum] <;> grind
      | succ k ih =>
        have t := ih (by omega)
        have u := Rat.mul_nonneg (show 0≤(i:Rat)+k by grind) (a i b k (by omega))
        unfold row at *;rw [sum];unfold gain at *;grind
    exact e m (by omega)
  suffices ∀ k, k≤n → total k m gain x ≤ 0 from this n (by omega)
  intro k h
  induction k with
  | zero => simp [total,sum] <;> grind
  | succ k ih =>
    have t := ih (by omega)
    have u := f k (by omega)
    unfold total at *;rw [sum];grind
end E612.Strait
