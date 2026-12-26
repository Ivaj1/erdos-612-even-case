import Odd.JumpWalk

/-! A necessary rank sensitivity of any prices for the exact six-layer
windows. The ranks in the two long tests can be chosen nonincreasing.
Three placements isolate different contacts far from the centre. The first
angular sector also contains an inexpensive three-step test at the centre.
This is a constraint on price families, not a fixed-rank negative walk. -/
namespace E612.Odd.Sector
open Port
set_option maxHeartbeats 4500000
abbrev Family := ℕ → Rate

def flux (P : Family) (r : ℕ) (a b : Letter) := P r a b - P r b a
def up (H t : ℕ) : Letter := (H*t+1,t+1)
def dn (H t : ℕ) : Letter := (H*t-1,t+1)
def mark (P : Family) (H t r : ℕ) := flux P r (up H t) (dn H t)

/-- With centred coordinates X,Y the third coordinate is -X-Y.
Here Y < -X-Y < X, with strict inequalities. -/
def region (H t : ℕ) (a b : Letter) : Prop :=
  a.1+2*b.1 < 3*(H*t) ∧ 3*(H*t)<2*a.1+b.1

def thin (H t : ℕ) (a b : Letter) : Prop :=
  region H t a b ∧ 13 ≤ a.2 ∧ a.2 ≤ 15 ∧ b.2=1 ∧
  H*t+550 ≤ a.1 ∧ a.1 ≤ H*t+700 ∧ H*t ≤ b.1+450 ∧ b.1+350 ≤ H*t

instance (H t : ℕ) (a b : Letter) : Decidable (thin H t a b) := by
  unfold thin region; infer_instance

/-- The three directed cuts around a thin contact. The last one has
neither excess equal to one. The coordinates are still centred at H. -/
def zone (j H t : ℕ) (a b : Letter) : Prop :=
  if j=0 then thin H t a b
  else if j=1 then
    a.2=1 ∧ 5 ≤ b.2 ∧ b.2 ≤ 12 ∧ H*t ≤ a.1+450 ∧ a.1+350 ≤ H*t ∧
    H*t ≤ b.1+325 ∧ b.1+125 ≤ H*t
  else
    5 ≤ a.2 ∧ a.2 ≤ 12 ∧ 13 ≤ b.2 ∧ b.2 ≤ 15 ∧
    H*t ≤ a.1+325 ∧ a.1+125 ≤ H*t ∧ H*t+550 ≤ b.1 ∧ b.1 ≤ H*t+700

instance (j H t : ℕ) (a b : Letter) : Decidable (zone j H t a b) := by
  unfold zone;split_ifs <;> infer_instance

def changes (j H t L : ℕ) : ℕ → Letter → Letter → List Port.Step → Bool
  | s,_,_,[] => decide (s=L)
  | s,a,b,(r,c)::rest =>
    decide (s=r ∨ r<s ∧ s≤r+2 ∧ zone j H t a b) && changes j H t L r b c rest

def count : ℕ → List Port.Step → ℕ
  | _,[] => 0
  | s,(r,_)::rest => (if s=r then 0 else 1) + count r rest

def Test (j H t L J n : ℕ) (a : Letter) (l : List Port.Step) :=
  obstruction L H t a l && changes j H t L J a a l && decide (count J l = n) &&
  decide (valid L H t L (up H t) (up H t) (dn H t)) &&
  decide (valid L H t J (up H t) (dn H t) (up H t))

def Large (P : Family) (M : ℕ → ℝ) (j H t L J : ℕ) (ε : ℝ) :=
  ∃ r s a b, L≤r ∧ r<s ∧ s≤r+2 ∧ s≤J ∧ zone j H t a b ∧
    M s - M r + ε ≤ flux P s a b - flux P r a b

variable {P : Family} {M : ℕ → ℝ} {j H t L J n : ℕ} {a b : Letter} {ε : ℝ}
  {l : List Port.Step}

theorem centre (h : ∀ r, L ≤ r → r ≤ J → Port.Good H r t (P r))
    (u : valid L H t L (up H t) (up H t) (dn H t))
    (v : valid L H t J (up H t) (dn H t) (up H t)) :
    mark P H t J - mark P H t L ≤ 1 := by
  have e := (Port.check v).1
  have i := h L le_rfl e _ _ _ (Port.check u).2.2.1
  have j := h L le_rfl e _ _ _ (Port.check u).2.2.2
  have k := h J e le_rfl _ _ _ (Port.check v).2.2.1
  have one : 1 ≤ H*t := by have := v.2.2.2.2.1;unfold dn at this;omega
  unfold Port.Pays at i j k
  rw [show (up H t).1=H*t+1 from rfl,Nat.cast_add,Nat.cast_one] at i j
  rw [show (dn H t).1=H*t-1 from rfl,Nat.cast_sub one,Nat.cast_one] at k
  unfold mark flux
  linarith only [i,j,k]

/-- Inequality is strict when at least one change was made.
Use a guard proposition to propagate strictness through the induction. -/
theorem add_chain (h : ∀ r, L ≤ r → r ≤ J → Port.Good H r t (P r))
    (small : ¬ Large P M j H t L J ε) (a b : Letter) (l : List Port.Step)
    (s : ℕ) (sj : s≤J) (walked : walk L H t a b l = true)
    (chg : changes j H t L s a b l = true) :
    let lhs := flux P s a b + M L - M s + 2*(↑(H*t*l.length) : ℝ)
    let rhs := 2*(mass b l : ℝ) + count s l * ε
    lhs ≤ rhs ∧ (0<count s l → lhs<rhs) := by
  induction l generalizing a b s with
  | nil =>
    rw [walk,decide_eq_true_eq] at walked
    rw [changes,decide_eq_true_eq] at chg
    simp [walked,chg,flux,count,mass]
  | cons e l ih =>
    obtain ⟨r,c⟩ := e
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at walked
    rw [changes,Bool.and_eq_true,decide_eq_true_eq] at chg
    have rj : r≤J := by have := chg.1;omega
    obtain ⟨rl,_,i,j⟩ := Port.check walked.1
    have f := h r rl rj _ _ _ i
    have g := h r rl rj _ _ _ j
    have pay : flux P r a b + 2*↑(H*t) ≤ flux P r b c + 2*(b.1:ℝ) := by
      unfold Port.Pays at f g
      unfold flux
      linarith only [f,g]
    have tail := ih b c r rj walked.2 chg.2
    dsimp only at tail ⊢
    rw [mass,count,List.length_cons,Nat.mul_succ]
    rcases chg.1 with eq|⟨rs,r2,t⟩
    · subst s
      simp only [zero_add,Nat.cast_add,↓reduceIte]
      constructor
      · linarith only [pay,tail.1]
      intro e
      linarith only [pay,tail.2 e]
    have gap : flux P s a b - flux P r a b < M s - M r + ε :=
      lt_of_not_ge (fun bad => small ⟨r,s,a,b,rl,rs,r2,sj,t,bad⟩)
    rw [ite_eq_right (show s≠r by omega)]
    simp only [Nat.cast_add,Nat.cast_one]
    constructor
    · linarith only [pay,tail.1,gap]
    intro _
    linarith only [pay,tail.1,gap]

theorem variation (h : ∀ r, L ≤ r → r ≤ J → Port.Good H r t (P r))
    (test : Test 0 H t L J n a l = true) (pos : 0<n) (lim : n*ε ≤ 1) :
    Large P (mark P H t) 0 H t L J ε := by
  simp only [Test,Bool.and_eq_true,obstruction,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨ok,neg⟩,change⟩,num⟩,u⟩,v⟩ := test
  have low := centre h u v
  have mass' : (mass a l : ℝ)+1 ≤ ↑(H*t*l.length) := by
    exact_mod_cast (show mass a l+1 ≤ H*t*l.length by omega)
  by_contra fail
  have chain := (add_chain h fail a a l J le_rfl ok change).2 (by omega)
  rw [num,show flux P J a a=0 by unfold flux;ring] at chain
  linarith only [chain,mass',low,lim]

theorem absolute (h : ∀ r, L ≤ r → r ≤ J → Port.Good H r t (P r))
    (test : Test j H t L J n a l = true) (pos : 0<n) (lim : n*ε ≤ 2) :
    Large P (fun _ => 0) j H t L J ε := by
  simp only [Test,Bool.and_eq_true,obstruction,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨ok,neg⟩,change⟩,num⟩,_⟩,_⟩ := test
  have mass' : (mass a l : ℝ)+1 ≤ ↑(H*t*l.length) := by
    exact_mod_cast (show mass a l+1 ≤ H*t*l.length by omega)
  by_contra fail
  have chain := (add_chain h fail a a l J le_rfl ok change).2 (by omega)
  rw [num,show flux P J a a=0 by unfold flux;ring] at chain
  linarith only [chain,mass',lim]

end E612.Odd.Sector
