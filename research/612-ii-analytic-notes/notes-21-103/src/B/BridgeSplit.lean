import BridgePay
namespace E612.Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g α β : Nat → Rat}


def Split (M : Nat → Prop) (α β : Nat → Rat) : Prop :=
  ∀ i, α (i+2)≤1 ∧ β (i+1)≤1 ∧ (M (i+1) → M (i+5) → α (i+2)+β (i+1)≤1)

def part (l : Rat) (T r x y z p q w : Int) :=
  l*edge T r x p y q+half T r y q z+U r z w

def Flex (α β : Nat → Rat) (T r : Int) (a u : Harbor.Seq) (M : Nat → Prop) (g : Nat → Rat) : Prop := ∀ i,
  (M i → M (i+3) → g i - g (i+3) ≤ (cost T r (u (i+1)) (u (i+2)) (u (i+3)):Rat)) ∧
  (M i → ¬M (i+3) → rate r*g i ≤ part (β i) T r (a (i+3)) (a (i+2)) (a (i+1)) (u (i+3)) (u (i+2)) (u (i+1))) ∧
  (¬M i → M (i+3) → -(rate r*g (i+3)) ≤ part (α i) T r (a (i+1)) (a (i+2)) (a (i+3)) (u (i+1)) (u (i+2)) (u (i+3)))

noncomputable def drawN (α : Nat → Rat) (M : Nat → Prop) (T r : Int) (a u : Harbor.Seq) (i : Nat) :=
  if M i then E T r a u i else if M (i+3) then (α i)*E T r a u i else 0
noncomputable def drawD (β : Nat → Rat) (M : Nat → Prop) (T r : Int) (a u : Harbor.Seq) (i : Nat) :=
  if M (i+3) then E T r a u (i+1) else if M i then (β i)*E T r a u (i+1) else 0

-- The four possible claims on the edge from n+3 to n+4.
theorem share (b : Split M α β) (w : Apart M) (bc : Covers T r a M) (s : Word T r a u) (n : Nat) :
    payL M T r a u (n+3)+drawN α M T r a u (n+2)+drawD β M T r a u (n+1)+payR M T r a u n ≤ E T r a u (n+2) := by
  have h1 := w (n+1)
  have h2 := w (n+2)
  have h5 := w (n+4)
  have h3 := w (n+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2 h3 h5
  by_cases h : M (n+3)
  · have h4 := h3 h
    have l1 : ¬M (n+1) := fun f => (h1 f).2 h
    have l2 : ¬M (n+2) := fun f => (h2 f).1 h
    simp only [payL,drawN,drawD,payR,Nat.add_assoc,Nat.reduceAdd,ite_eq_left h,
      ite_eq_right l1,ite_eq_right l2,ite_eq_right h4.1,ite_eq_right h4.2,E,edge]
    grind
  have e : 0≤E T r a u (n+2) := unmarked s.hr (s.hu (n+2)) (s.hu (n+3)) (fun b => h (bc _ b))
    (pair s (n+2)) (s.ha _) (s.ha _)
  obtain ⟨hA,hB,hAB⟩:=b n
  have := nn (show 0≤1-α (n+2) by grind) e
  have := nn (show 0≤1-β (n+1) by grind) e
  have mix (l : M (n+1)) (j : M (n+5)) := nn (show 0≤1-α (n+2)-β (n+1) by have := hAB l j; grind) e
  simp only [payL,drawN,drawD,payR,Nat.add_assoc,Nat.reduceAdd,ite_eq_right h]
  grind

end E612.Bridge
