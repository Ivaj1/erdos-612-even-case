import Odd.Blocks

/-!
A flexible version of the even-k chain from Hangdi Chen and Yaojun Chen,
arXiv:2609.03346, Section 2. We take the original divisible degree.
The number g of classes on each shoulder of the exceptional layer may vary.
The class bound q on the ordinary pairs can be taken constant.
-/
namespace E612.Odd.Arc
open Finset
variable {m k d g q s : ℕ} {Z : ℕ → ℕ}

/-- m ordinary triples, followed by four closing layers. -/
def chain (m : ℕ) (B C : ℕ → ℕ) (a e b : ℕ) (i : ℕ) :=
  if i < 3*m then tri (fun _ => 1) B C i else if i = 3*m then 1 else
    if i = 3*m+1 then a else if i = 3*m+2 then e else b

def sizes (m d s : ℕ) (Z : ℕ → ℕ) :=
  chain m (fun j => d-Z j) (fun j => Z (j+1)) (d-Z m) (d-s) (Z 0)

def groups (m k g : ℕ) :=
  chain m (fun j => m+1-j) (fun j => j+2) g (k-g) g

def limits (m d s q : ℕ) (Z : ℕ → ℕ) :=
  chain m (fun _ => q) (fun _ => q)
    (Z 0 + 1 - s) (d-Z m + Z 0 - s) (Z 0 + 1 - s)

theorem enumerate (P : ℕ → Prop) (m : ℕ) (ordinary : ∀ j < m,
    P (3*j) ∧ P (3*j+1) ∧ P (3*j+2))
    (special : P (3*m) ∧ P (3*m+1) ∧ P (3*m+2) ∧ P (3*m+3)) :
    ∀ i < 3*m+4, P i := by
  intro i hi
  by_cases h : i < 3*m
  · obtain ⟨h₀,h₁,h₂⟩ := ordinary (i/3) (by omega)
    obtain e|e|e : i = 3*(i/3) ∨ i = 3*(i/3)+1 ∨ i = 3*(i/3)+2 := by omega
    · rwa [e]
    · rw [e]; exact h₁
    · rw [e]; exact h₂
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := special
    obtain e|e|e|e : i = 3*m ∨ i = 3*m+1 ∨ i = 3*m+2 ∨ i = 3*m+3 := by omega
    all_goals rw [e]; assumption

theorem normal (B C : ℕ → ℕ) (a e b j : ℕ) (hj : j < m) :
    let F := chain m B C a e b
    F (3*j) = 1 ∧ F (3*j+1) = B j ∧ F (3*j+2) = C j ∧ F (3*j+3) = 1 := by
  dsimp only [chain]
  rw [ite_eq_left (by omega : 3*j < 3*m),ite_eq_left (by omega : 3*j+1 < 3*m),
    ite_eq_left (by omega : 3*j+2 < 3*m),tri0,tri1,tri2,show 3*j+3 = 3*(j+1) by omega]
  split_ifs <;> simp only [tri0] <;> first | trivial | omega

theorem closing (m : ℕ) (B C : ℕ → ℕ) (a e b : ℕ) :
    let F := chain m B C a e b
    F (3*m) = 1 ∧ F (3*m+1) = a ∧ F (3*m+2) = e ∧ F (3*m+3) = b := by
  simp [chain]

theorem Bnext (d s : ℕ) (Z : ℕ → ℕ) (j : ℕ) (hj : j < m) :
    sizes m d s Z (3*j+4) = d-Z (j+1) := by
  rw [show 3*j+4 = 3*(j+1)+1 by omega]
  unfold sizes chain
  split_ifs <;> first | rw [tri1] | omega | rw [show j+1 = m by omega]

structure Valid (m k d g q s : ℕ) (Z : ℕ → ℕ) : Prop where
  count : k = m+3
  length : 0 < m
  deg : 2 ≤ d
  groups : 1 ≤ g ∧ g+2 ≤ k
  slack : 1 ≤ s ∧ s ≤ Z 0 ∧ Z 0 ≤ d-Z m ∧ d-Z m + Z 0 ≤ d
  slope : 0 < q
  shoulders : d-Z m ≤ g * (Z 0 + 1 - s)
  center : d-s ≤ (k-g) * (d-Z m + Z 0 - s)
  regular : ∀ j < m, q ≤ d-Z j ∧ d-Z j ≤ (m+1-j)*q ∧
    q ≤ Z (j+1) ∧ Z (j+1) ≤ (j+2)*q ∧ Z j + q ≤ Z (j+1)+1

set_option maxHeartbeats 4000000 in
theorem valid (h : Valid m k d g q s Z) :
    Blk k (3*m+4) d (sizes m d s Z) (groups m k g) (limits m d s q Z) := by
  obtain ⟨hk,hm,hd,hg,hs,hq,hs₁,hs₂,hreg⟩ := h
  let A := sizes m d s Z
  let G := groups m k g
  let Q := limits m d s q Z
  have ordinary : ∀ j < m, A (3*j) = 1 ∧ A (3*j+1) = d-Z j ∧ A (3*j+2) = Z (j+1) ∧
      A (3*j+3) = 1 ∧ A (3*j+4) = d-Z (j+1) ∧
      G (3*j) = 1 ∧ G (3*j+1) = m+1-j ∧ G (3*j+2) = j+2 ∧ G (3*j+3) = 1 ∧
      Q (3*j) = 1 ∧ Q (3*j+1) = q ∧ Q (3*j+2) = q ∧ Q (3*j+3) = 1 := by
    intro j hj
    obtain ⟨a,b,c,e⟩ := normal (fun j => d-Z j) (fun j => Z (j+1)) (d-Z m) (d-s) (Z 0) j hj
    exact ⟨a,b,c,e,Bnext d s Z j hj,
      (normal (fun j => m+1-j) (fun j => j+2) g (k-g) g j hj).1,
      (normal (fun j => m+1-j) (fun j => j+2) g (k-g) g j hj).2.1,
      (normal (fun j => m+1-j) (fun j => j+2) g (k-g) g j hj).2.2.1,
      (normal (fun j => m+1-j) (fun j => j+2) g (k-g) g j hj).2.2.2,
      normal _ _ _ _ _ j hj⟩
  have lastA : A (3*m) = 1 ∧ A (3*m+1) = d-Z m ∧ A (3*m+2) = d-s ∧ A (3*m+3) = Z 0 :=
    closing _ _ _ _ _ _
  have lastG : G (3*m) = 1 ∧ G (3*m+1) = g ∧ G (3*m+2) = k-g ∧ G (3*m+3) = g :=
    closing _ _ _ _ _ _
  have lastQ : Q (3*m) = 1 ∧ Q (3*m+1) = Z 0 + 1 - s ∧ Q (3*m+2) = d-Z m + Z 0 - s ∧
      Q (3*m+3) = Z 0 + 1 - s := closing _ _ _ _ _ _
  have zero := ordinary 0 hm
  norm_num at zero
  let P := fun i => 0 < G i ∧ 0 < A i ∧ A i ≤ G i * Q i ∧ Q i ≤ A i ∧
    (i+1 < 3*m+4 → G i + G (i+1) ≤ k) ∧
    (i+2 < 3*m+4 → d + Q (i+1) ≤ A i + A (i+1) + A (i+2))
  have loc : ∀ i < 3*m+4, P i := by
    apply enumerate
    · intro j hj
      obtain ⟨a,b,c,e,f,i,l,n,o,x,y,z,w⟩ := ordinary j hj
      obtain ⟨v₁,v₂,v₃,v₄,v₅⟩ := hreg j hj
      dsimp only [P]
      simp only [a,b,c,e,f,i,l,n,o,x,y,z,w,Nat.one_mul, Nat.add_assoc, Nat.reduceAdd]
      omega
    · obtain ⟨a,b,c,e⟩ := lastA
      obtain ⟨f,i,l,n⟩ := lastG
      obtain ⟨o,x,y,z⟩ := lastQ
      dsimp only [P]
      simp only [a,b,c,e,f,i,l,n,o,x,y,z,Nat.one_mul,Nat.add_assoc,Nat.reduceAdd]
      omega
  change Blk k (3*m+4) d A G Q
  refine ⟨by omega, fun i hi => (loc i hi).1,fun i hi => (loc i hi).2.1,
    fun i hi => (loc i hi).2.2.1,fun i hi => (loc i hi).2.2.2.1,
    fun i hi => (loc i (by omega)).2.2.2.2.1 hi,?_,
    fun i hi => (loc i (by omega)).2.2.2.2.2 hi,?_,?_,?_,?_,?_,?_⟩
  all_goals (try simp only [show 3*m+4-1 = 3*m+3 by omega, show 3*m+4-2 = 3*m+2 by omega]) <;> omega

theorem count (h : Valid m k d g q s Z) :
    (∑ i ∈ range (3*m+4), sizes m d s Z i) + s = (m+2)*d + m+1 := by
  have partialsum : ∀ j ≤ m, (∑ i ∈ range (3*j), sizes m d s Z i) + Z 0 =
      j*d+j+Z j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hi := ih (by omega)
      have le : Z j ≤ d := by
        have := h.slope; have := (h.regular j hj).1; omega
      have he : sizes m d s Z (3*j) = 1 ∧ sizes m d s Z (3*j+1) = d-Z j ∧
          sizes m d s Z (3*j+2) = Z (j+1) ∧ sizes m d s Z (3*j+3) = 1 :=
        normal _ _ _ _ _ j hj
      rw [show 3*(j+1) = 3*j+3 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
        he.1,he.2.1,he.2.2.1,Nat.succ_mul j d]
      omega
  have hh := partialsum m le_rfl
  have he : sizes m d s Z (3*m) = 1 ∧ sizes m d s Z (3*m+1) = d-Z m ∧
      sizes m d s Z (3*m+2) = d-s ∧ sizes m d s Z (3*m+3) = Z 0 :=
    closing _ _ _ _ _ _
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,he.1,he.2.1,
    he.2.2.1,he.2.2.2,Nat.add_mul]
  have := h.slack
  omega

theorem negative {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t)
    (h : Valid m (2*r) (t*(3*r-1)) g q (t+(2*r-1)) Z) :
    ¬Claim r (t*(3*r-1)) := by
  have H := valid h
  refine refute hr ht (by have := H.hp; omega : 2 ≤ 3*m+4) H.good
    (fun i => by simp [Nat.add_mod_right]) ?_
  have eq : (∑ i ∈ range (3*m+4), sizes m (t*(3*r-1)) (t+(2*r-1)) Z (i%(3*m+4))) =
      ∑ i ∈ range (3*m+4), sizes m (t*(3*r-1)) (t+(2*r-1)) Z i :=
    sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [eq]
  have hm := h.count
  have calc1 : (m+2)*(t*(3*r-1)) = r*t*(3*m+4)+t := by
    have e : (m+2)*(3*r-1) = r*(3*m+4)+1 := by
      have h₁ := Nat.sub_add_cancel (show 1 ≤ 3*r by omega)
      have h₂ := congrArg (fun x : ℕ => (m+2)*x) h₁
      have h₃ := congrArg (fun x : ℕ => r*x) hm
      nlinarith only [h₁,h₂,h₃,hm]
    rw [mul_left_comm, e]; ring
  have := count h
  omega

end E612.Odd.Arc
