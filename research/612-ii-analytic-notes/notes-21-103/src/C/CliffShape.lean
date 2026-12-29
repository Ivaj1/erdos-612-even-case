import CliffBase
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}

def Head (r b x s t : Int) :=
  0≤t ∧
  (x≤1530*r → 2420*s≤t) ∧
  (x≤2940*r → 1630*s≤t) ∧
  (x≤3751*r → 840*s≤t) ∧
  (3751*r≤x → x<4419*r-141*b → 1960*s≤t) ∧
  (4419*r-141*b≤x → x<4871*r-137*b → 1100*s≤t) ∧
  (4871*r-137*b≤x → x≤5251*r → 50*s≤t) ∧
  (5251*r≤x → x<5379*r-132*b → 1960*s≤t) ∧
  (5251*r≤x → x<7921*r-308*b → 1000*s≤t)

def Picks (r b x : Int) :=
  (231*r-46*b≤x ∧ x<1041*r+26*b) ∨ (1604*r-66*b≤x ∧ x<2337*r+9*b) ∨
  (3026*r-86*b≤x ∧ x<3751*r) ∨ (4871*r-137*b≤x ∧ x<5251*r)

def Outer (r b x : Int) :=
  x<3751*r ∨ (4013*r-145*b≤x ∧ x<4431*r+22*b) ∨
    (4419*r-141*b≤x ∧ x<5251*r)

def Rate (r b x p q w : Int) :=
  Head r b x (2*q-p-w) (1000*(51*(p+q+w-27)-2*(q-w)+13*(q-p))) ∧
   (p+q+w≤26 → p+q+w=26 ∧ ((q=15 ∧ Picks r b x) ∨ (16≤q ∧ Outer r b x)))

theorem plain (a : 0<s) (i : 2420*s≤t) : Head r b x s t := by unfold Head;omega

theorem paid (c : Fit r b x y p q w) (a : 28≤p+q+w) : Rate r b x p q w := by
  have :=c.hp;have :=c.hw;have :=c.hq;have :=c.top;have :=c.first
  have t:=c.phase;unfold Shift at t
  have v:=c.low;unfold Floor at v
  have l:=c.left;have g:=c.right
  refine ⟨?_,by omega⟩
  by_cases z : 2420*(2*q-p-w) ≤ 1000*(51*(p+q+w-27)-2*(q-w)+13*(q-p))
  · exact plain (by omega) z
  have s : (p=17 ∧ q=11 ∧ w=1) ∨ (p=15 ∧ q=12 ∧ w=1) ∨
      (p=14 ∧ q=12 ∧ w=2) ∨ (p=14 ∧ q=13 ∧ w=1) := by omega
  rcases s with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals unfold Head;omega

theorem quiet (c : Fit r b x y p q w) (a : p+q+w=27) : Rate r b x p q w := by
  have :=c.hp;have :=c.hw;have :=c.hq;have :=c.second
  have t:=c.phase;unfold Shift at t
  have v:=c.low;unfold Floor at v
  have g:=(c.tight (by omega)).2
  refine ⟨?_,by omega⟩
  by_cases z : 2420*(2*q-p-w) ≤ 1000*(51*(p+q+w-27)-2*(q-w)+13*(q-p))
  · exact plain (by omega) z
  have s : (q=14 ∧ w=1) ∨ (q=14 ∧ w=2) ∨ (q=14 ∧ w=3) ∨
    (q=15 ∧ w=1) ∨ (q=15 ∧ w=2) ∨ (q=16 ∧ w=1) := by omega
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals unfold Head;omega

theorem minor (c : Fit r b x y p q w) (a : p+q+w=26) (s : q=15) :
    Rate r b x p q w := by
  have :=c.hp;have :=c.hw;have :=c.pos
  have t:=c.phase;unfold Shift at t
  have v:=c.low;unfold Floor at v
  obtain ⟨f,g⟩:=c.tight (by omega)
  subst q
  have u : w≤5 := by
    by_cases h : 6≤w
    · have :=Int.mul_le_mul_of_nonneg_right (show p≤5 by omega) (show 0≤x+2*y+1000*r*(2*15-27) by omega)
      omega
    omega
  have h : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 := by omega
  rw [show p=11-w by omega] at f
  rcases h with rfl|rfl|rfl|rfl|rfl
  all_goals unfold Rate Head Picks;omega
end E612.Cliff
