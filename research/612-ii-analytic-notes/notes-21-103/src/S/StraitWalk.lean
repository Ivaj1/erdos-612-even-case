import StraitFill
namespace E612.Strait
set_option maxHeartbeats 3200000
def Wide (n : Nat) (d : Vec) : Prop := ∀ i, ∀ k, i≤k → k≤n → d i≤d k
def span (d : Vec) : Vec := fun i => d (i+1)-d i
def zero : Mat := fun _ _ => 0
inductive Walk (n m : Nat) (a b : Mat) (d u : Vec) : Rat → Rat → Rat → Prop where
| done (D U : Rat) : Walk n m a b d u D U 0
| move {D U X Y f g t s : Rat} {i j : Nat}
    (hi : i<n) (hj : j<m) (ht : 0<t)
    (horizontal : f≤D ∧ f≤d (i+1) ∧ d i≤X ∧ X+a i j*t≤f)
    (vertical : U≤g ∧ u j≤g ∧ Y≤u (j+1) ∧ g+b j i*t≤Y)
    (tail : Walk n m a b d u X Y s) : Walk n m a b d u D U (t+s)

variable {n m : Nat} {a b : Mat} {d u : Vec} {D U T : Rat}

def Stores (n m : Nat) (a b : Mat) (d u : Vec) (D U : Rat) (x : Mat) : Prop :=
  Feasible n m a b (span d) (span u) x ∧
  (∀ i, i<n → row m a x i ≤ max 0 (D-d i)) ∧
  (∀ j, j<m → row n b (tr x) j ≤ max 0 (u (j+1)-U)) ∧
  (∀ i, i<n → ∀ j, j<m → x i j ≠ 0 → d i<D ∧ U<u (j+1))

theorem zeroRow (a : Mat) (i m : Nat) : row m a zero i=0 := by
  induction m with
  | zero => rfl
  | succ k ih => unfold row zero at *;rw [sum,ih];grind

theorem zeroTotal (a : Mat) (n m : Nat) : total n m a zero=0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold total at *;rw [sum,ih,zeroRow];grind

theorem empty (p : Wide n d) (q : Wide m u) (a b : Mat) (D U : Rat) :
    Stores n m a b d u D U zero := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i _ j _;exact Rat.le_refl
  · intro i _ k _ j _ l _ _ _;exact Or.inl rfl
  · intro i h;rw [zeroRow];unfold span;have := p i (i+1) (by omega) h;grind
  · intro j h;change row n b zero j ≤ _;rw [zeroRow]
    unfold span;have := q j (j+1) (by omega) h;grind
  · intro i _;rw [zeroRow];grind
  · intro j _;change row n b zero j ≤ _;rw [zeroRow];grind
  intro i _ j _ h;exact False.elim (h rfl)

theorem prepend {i j : Nat} {X Y f g t : Rat} {x : Mat}
    (p : Wide n d) (q : Wide m u) (pa : Positive n m a) (pb : Positive m n b)
    (hi : i<n) (hj : j<m) (ht : 0<t)
    (h : f≤D ∧ f≤d (i+1) ∧ d i≤X ∧ X+a i j*t≤f)
    (v : U≤g ∧ u j≤g ∧ Y≤u (j+1) ∧ g+b j i*t≤Y)
    (e : Stores n m a b d u X Y x) : Stores n m a b d u D U (add x i j t) := by
  have ap := Rat.mul_pos (pa i hi j hj) ht
  have bs := Rat.mul_pos (pb j hj i hi) ht
  have r : row m a x i ≤ X-d i := by have := e.2.1 i hi;grind
  have c : row n b (tr x) j ≤ u (j+1)-Y := by have := e.2.2.1 j hj;grind
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro k kn l lm;have := e.1.1 k kn l lm;unfold add;grind
  · intro k kn f' fn l lm g' gm kf lg
    have := e.1.2.1 k kn f' fn l lm g' gm kf lg
    by_cases b0 : k=i ∧ l=j
    · have r0 := p (i+1) f' (by omega) (by omega)
      have := e.2.2.2 f' fn g' gm
      unfold add;grind
    by_cases b0 : f'=i ∧ g'=j
    · have r0 := q (l+1) j (by omega) (by omega)
      have := e.2.2.2 k kn l lm
      unfold add;grind
    unfold add;grind
  · intro k kn;rw [rowAdd _ _ _ _ _ _ hj]
    have := e.1.2.2.1 k kn;unfold span at *;grind
  · intro l lm;rw [trAdd,rowAdd _ _ _ _ _ _ hi]
    have := e.1.2.2.2 l lm;unfold span at *;grind
  · intro k kn;rw [rowAdd _ _ _ _ _ _ hj]
    have := e.2.1 k kn;grind
  · intro l lm;rw [trAdd,rowAdd _ _ _ _ _ _ hi]
    have := e.2.2.1 l lm;grind
  intro k kn l lm
  have := e.2.2.2 k kn l lm
  unfold add;grind

theorem matrix (p : Wide n d) (q : Wide m u) (pa : Positive n m a) (pb : Positive m n b)
    (path : Walk n m a b d u D U T) :
    ∃ x, Feasible n m a b (span d) (span u) x ∧ total n m one x=T := by
  suffices ∃ x, Stores n m a b d u D U x ∧ total n m one x=T by
    obtain ⟨x,e,t⟩ := this
    exact ⟨x,e.1,t⟩
  induction path with
  | done D U => exact ⟨zero,empty p q a b D U,zeroTotal _ _ _⟩
  | move i j t h v _ ih =>
    obtain ⟨x,e,r⟩ := ih
    refine ⟨_,prepend p q pa pb i j t h v e,?_⟩
    rw [totalAdd _ _ _ i j,r];unfold one;grind

theorem walkShot (p : Wide n d) (q : Wide m u) (pa : Positive n m a) (pb : Positive m n b)
    (ma : Rising n m a) (mb : Rising m n b) (path : Walk n m a b d u D U T) :
    ∃ x, Shot n m a b (span d) (span u) x ∧ total n m one x=T := by
  obtain ⟨x,e,r⟩ := matrix p q pa pb path
  obtain ⟨z,k,h⟩ := saturate e pa pb ma mb
  exact ⟨z,k,h.trans r⟩
end E612.Strait
