import JettyWays
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

def leftSum (b t : Series) (i j : Nat) := centers t i j+b i-b j
def rightSum (a t : Series) (i j : Nat) := centers t i j+a j-a i
def ruleOn (a b t : Series) (i j : Nat) := ∀ h k l : Int,
    0≤h → 0≤k → 0≤l → 1≤h+k+l → 5*h+6*k+54*l<centers t i j →
    rightSum a t i j≤ -2*h-2*k-4*l ∨ leftSum b t i j≤5*h+4*k-l

theorem trade (hr : 16≤r) (w : Core r n a b t) (lo : i≤j) (hi : j≤n) :
    ruleOn a b t i j := by
  intro h k l u v f c d
  unfold rightSum leftSum
  by_cases e : centers t i j + a j - a i ≤ -2*h-2*k-4*l
  · exact Or.inl e
  by_cases g : centers t i j + b i - b j ≤ 5*h+4*k-l
  · exact Or.inr g
  obtain ⟨N,z⟩:=budgets hr u v f c (H:=centers t i j-1) (by omega)
    _ _ _ _ (w.line.on i (by omega)) (w.line.on j hi) (by omega) (by omega)
  have p:=bestPart w lo hi z
  rw [showCosts] at p;omega

theorem payoffs (s : ruleOn a b t i j) :
    reduced a b t i j≤5 ∧
    (7≤centers t i j → rightSum a t i j≤ -2 ∨ leftSum b t i j≤4) ∧
    (55≤centers t i j → rightSum a t i j≤ -4*((centers t i j-1)/54) ∨
      leftSum b t i j≤ -((centers t i j-1)/54)) := by
  refine ⟨?_,fun e=>s 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),?_⟩
  · have m:=s 1 0 0 (by omega) (by omega) (by omega) (by omega)
    unfold rightSum leftSum at m
    unfold reduced;omega
  intro e
  have m:=s 0 0 ((centers t i j-1)/54) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

theorem loopless (w : Core r n a b t) (lo : i<j) (hi : j≤n) :
    a i≠a j ∨ b i≠b j := by
  by_cases g : a i=a j
  · by_cases h : b i=b j
    · have s : Road r upper (a i) (b i) (a j) (b j) 0 0 := by
        rw [g,h];exact .stop (w.line.on _ hi).2.1
      have :=bestPart w (by omega) hi s
      have :=Shore.past (trim w.line hi) (by omega : i≤j);omega
    exact Or.inr h
  exact Or.inl g
end E612.Jetty
