import Std

/- CXXVIII, section 3. A crossing may end exactly on the diagonal. This auxiliary
   argument makes the partition precise for arbitrary stretches of zero signs.
   F i is the sum of the first i costs. The two local endpoint hypotheses include
   the omitted prefixes. The shared edge is charged once by the joint estimate. -/
namespace E612.Crossing

theorem first (D : Nat → Int) (n : Nat) (h : ∃ i, i ≤ n ∧ D i ≤ 0) :
    ∃ i, i ≤ n ∧ D i ≤ 0 ∧ ∀ k, k < i → 0 < D k := by
  induction n with
  | zero =>
    obtain ⟨i,hi,u⟩ := h
    exact ⟨i,hi,u,fun k hk => by omega⟩
  | succ n ih =>
    by_cases v : ∃ k, k ≤ n ∧ D k ≤ 0
    · obtain ⟨i,hi,a,b⟩ := ih v
      exact ⟨i,by omega,a,b⟩
    obtain ⟨i,hi,u⟩ := h
    refine ⟨i,hi,u,?_⟩
    intro k hk
    by_cases g : 0 < D k
    · exact g
    exact False.elim (v ⟨k,by omega,by omega⟩)

theorem middle (D F : Nat → Int) (n : Nat)
    (speed : ∀ i, i < n → D (i+1)-D i ≤ 2*(F (i+1)-F i))
    (a b : Nat) (u : a ≤ b) (v : b ≤ n) : D b-D a ≤ 2*(F b-F a) := by
  induction b with
  | zero =>
    have : a=0 := by omega
    rw [this]
    omega
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h]
      omega
    have := ih (by omega) (by omega)
    have := speed b (by omega)
    omega

theorem close (D F : Nat → Int) (n : Nat) (a b : Int)
    (neg : ∃ i, i ≤ n ∧ D i ≤ 0) (pos : ∃ j, j ≤ n ∧ 0 ≤ D j)
    (speed : ∀ i, i < n → D (i+1)-D i ≤ 2*(F (i+1)-F i))
    (left : ∀ i, i ≤ n → D i ≤ 0 → (∀ k, k < i → 0 < D k) →
      D i ≤ 2*(F i-F 0)-a)
    (right : ∀ j, j ≤ n → 0 ≤ D j → (∀ k, j < k → k ≤ n → D k < 0) →
      -D j ≤ 2*(F n-F j)-b)
    (joint : ∀ j, j < n → (∀ k, k ≤ j → 0 < D k) →
      (∀ k, j < k → k ≤ n → D k < 0) → a+b ≤ 2*(F n-F 0)) :
    a+b ≤ 2*(F n-F 0) := by
  obtain ⟨i,hi,ni,before⟩ := first D n neg
  have rev : ∃ k, k ≤ n ∧ -D (n-k) ≤ 0 := by
    obtain ⟨j,hj,u⟩ := pos
    refine ⟨n-j,by omega,?_⟩
    rw [show n-(n-j)=j by omega]
    omega
  obtain ⟨l,hl,pl,last⟩ := first (fun k => -D (n-k)) n rev
  let j := n-l
  change -D j ≤ 0 at pl
  have after (k : Nat) (hk : j < k) (v : k ≤ n) : D k < 0 := by
    have h := last (n-k) (by omega)
    rw [show n-(n-k)=k by omega] at h
    omega
  by_cases u : i ≤ j
  · have := left i hi ni before
    have := right j (by omega) (by omega) after
    have := middle D F n speed i j u (by omega)
    omega
  · exact joint j (by omega) (fun k hk => before k (by omega)) after

end E612.Crossing

#check @E612.Crossing.close
#print axioms E612.Crossing.first
#print axioms E612.Crossing.middle
#print axioms E612.Crossing.close
