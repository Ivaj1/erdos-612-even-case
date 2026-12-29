import StraitSum
namespace E612.Strait
set_option maxHeartbeats 3200000
abbrev Vec := Nat → Rat
def Chain (n m : Nat) (x : Mat) : Prop :=
  ∀ i, i<n → ∀ k, k<n → ∀ j, j<m → ∀ l, l<m → i<k → j<l → x i j=0 ∨ x k l=0

def Feasible (n m : Nat) (a b : Mat) (v w : Vec) (x : Mat) : Prop :=
  (∀ i, i<n → ∀ j, j<m → 0≤x i j) ∧ Chain n m x ∧
  (∀ i, i<n → row m a x i ≤ v i) ∧ (∀ j, j<m → row n b (tr x) j ≤ w j)
def Best (n m : Nat) (a b : Mat) (v w : Vec) (x : Mat) : Prop :=
  Feasible n m a b v w x ∧
  ∀ y, Feasible n m a b v w y → total n m one y = total n m one x →
    total n m gain y ≤ total n m gain x
variable {n m : Nat} {a b : Mat} {v w : Vec} {x : Mat}

theorem chainShape (n m : Nat) : Shape mix (Chain n m) := by
  unfold Chain
  apply every
  intro i _
  apply every
  intro k _
  apply every
  intro j _
  apply every
  intro l _
  apply rule;intro _
  apply rule;intro _
  exact alt (equal (affine_at i j)) (equal (affine_at k l))

theorem boundShape (h : Mat → Rat) (l : Linear mix h) (z : Rat) :
    Shape mix (fun x => h x ≤ z) := by
  have g : Linear mix (fun x => z-h x) := by intro x y t;have := l x y t;grind
  have e : (fun x => h x ≤ z)=(fun x => 0≤z-h x) := by funext x;apply propext;grind
  rw [e];exact weak g

theorem boxShape (n m : Nat) (a b : Mat) (v w : Vec) :
    Shape mix (Feasible n m a b v w) := by
  unfold Feasible
  refine both ?_ (both (chainShape n m) (both ?_ ?_))
  · apply every;intro i _
    apply every;intro j _
    exact weak (affine_at i j)
  · apply every;intro i _
    exact boundShape _ (affine_row a m i) (v i)
  apply every;intro j _
  apply boundShape
  intro x y t
  exact affine_row b n j (tr x) (tr y) t

theorem select (e : Feasible n m a b v w x) :
    ∃ y, Best n m a b v w y ∧ total n m one y=total n m one x := by
  let c := total n m one x
  have l : Linear mix (fun z => total n m one z-c) := by
    intro X Y t;have := affine_total one n m X Y t;grind
  have h := both (boxShape n m a b v w) (equal l)
  have f := optimum h (affine_total gain n m) (fun z hz => unpaid z hz.1.1)
  obtain ⟨y,⟨b0,b1⟩,high⟩ := f ⟨x,e,by unfold c;grind⟩
  have c1 : total n m one y=c := by grind
  exact ⟨y,⟨b0,fun z vz tz => high z ⟨vz,by rw [tz,c1];grind⟩⟩,c1⟩

theorem exchangeAxes (e : Feasible n m a b v w x) : Feasible m n b a w v (tr x) := by
  exact ⟨fun i p j q => e.1 j q i p,
    fun i p k q j r l s t u => e.2.1 j r l s i p k q u t,e.2.2.2,e.2.2.1⟩

theorem turnBest (e : Best n m a b v w x) : Best m n b a w v (tr x) := by
  refine ⟨exchangeAxes e.1,?_⟩
  intro y f k
  have u : tr one = one := rfl
  have v0 : tr gain = gain := by funext i j;unfold gain tr;grind
  have v1 := transpose m n one y
  have v2 := transpose n m one x
  rw [u] at v1 v2
  have h := e.2 (tr y) (exchangeAxes f) (by rw [v1,k,v2])
  have v3 := transpose m n gain y
  have v4 := transpose n m gain x
  rw [v0] at v3 v4
  rw [v4,←v3]
  exact h
end E612.Strait
