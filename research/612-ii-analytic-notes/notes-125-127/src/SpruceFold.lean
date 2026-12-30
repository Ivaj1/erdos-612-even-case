import Std
namespace E612.Spruce
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
abbrev Rates := Nat → Rat
variable {A B C D U V F M K T : Rates} {a b c d x y h i j k n r s u v : Nat}
variable {e f g l z t p q w m : Rat}

def low (A : Rates) : Nat → Rat
  | 0 => A 0
  | i+1 => min (low A i) (A (i+1))

def high (A : Rates) : Nat → Rat
  | 0 => A 0
  | i+1 => max (high A i) (A (i+1))

theorem lowAt (A : Rates) (j : Nat) : ∃i, i≤j ∧ low A j=A i := by
  induction j with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ j ih =>
    obtain ⟨i,h,k⟩:=ih;rw [low,k]
    by_cases a : A i≤A (j+1)
    · exact ⟨i,by omega,by grind⟩
    exact ⟨j+1,by omega,by grind⟩

theorem highAt (A : Rates) (j : Nat) : ∃i, i≤j ∧ high A j=A i := by
  induction j with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ j ih =>
    obtain ⟨i,h,k⟩:=ih;rw [high,k]
    by_cases a : A i≤A (j+1)
    · exact ⟨j+1,by omega,by grind⟩
    exact ⟨i,by omega,by grind⟩

theorem lowLe (A : Rates) (h : i≤j) : low A j≤A i := by
  induction j with
  | zero => rw [show i=0 by omega,low];grind
  | succ j ih =>
    rw [low]
    by_cases e : i=j+1
    · rw [e];grind
    have :=ih (by omega);grind

theorem leHigh (A : Rates) (h : i≤j) : A i≤high A j := by
  induction j with
  | zero => rw [show i=0 by omega,high];grind
  | succ j ih =>
    rw [high]
    by_cases e : i=j+1
    · rw [e];grind
    have :=ih (by omega);grind

def row (A B : Rates) : Rates := fun i=>min (low A i) (B i)
def value (A B : Rates) (h : Nat) := high (row A B) h

theorem selected (A B : Rates) (h : Nat) :
    ∃i, i≤h ∧ value A B h=min (low A i) (B i) := highAt _ _
theorem offer (A B : Rates) (u : i≤h) :
    min (low A i) (B i)≤value A B h := leHigh (row A B) u

theorem lower (A B : Rates) (h : A i≤B i) : low A i≤value A B i := by
  have :=offer A B (show i≤i by omega)
  have :=lowLe A (show i≤i by omega);grind

theorem zero (i : Nat) (v : ∀ j,j≤i → 0≤A j) (h : A i≤B i) : 0≤value A B i := by
  have :=lower A B h
  obtain ⟨j,u,e⟩:=lowAt A i;have :=v j u;grind

end E612.Spruce
