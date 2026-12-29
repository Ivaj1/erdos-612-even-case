import RimPath
namespace E612.Bridge
open Harbor
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g : Nat → Rat}

def Apart (M : Nat → Prop) : Prop := ∀ i, M i → ¬M (i+1) ∧ ¬M (i+2)
def wide (T r : Int) (a : Harbor.Seq) (i : Nat) := 2*(a (i+1)+a i)≤3*T*r-T+1
def Covers (T r : Int) (a : Harbor.Seq) (M : Nat → Prop) : Prop := ∀ i, mark T r a i → M i

theorem widen (s : Word T r a u) (d : Period n a) :
    Apart (wide T r a) ∧ Covers T r a (wide T r a) ∧ Period n (wide T r a) := by
  refine ⟨?_,?_,?_⟩
  · intro i b
    have := s.triple i
    have := s.hu i
    have := s.ha (i+1)
    have := s.ha (i+3)
    unfold wide at *
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega
  · intro i b; unfold mark lit at b; unfold wide; omega
  intro i; unfold wide; rw [show i+n+1=i+1+n by omega,d,d]

def Terms (T r : Int) (a u : Harbor.Seq) (M : Nat → Prop) (g : Nat → Rat) : Prop := ∀ i,
  (M i → M (i+3) → g i - g (i+3) ≤ (cost T r (u (i+1)) (u (i+2)) (u (i+3)):Rat)) ∧
  (M i → ¬M (i+3) → rate r*g i ≤ single T r (a (i+3)) (a (i+2)) (a (i+1)) (u (i+3)) (u (i+2)) (u (i+1))) ∧
  (¬M i → M (i+3) → -(rate r*g (i+3)) ≤ single T r (a (i+1)) (a (i+2)) (a (i+3)) (u (i+1)) (u (i+2)) (u (i+3)))

noncomputable def amount (M : Nat → Prop) (r : Int) (g : Nat → Rat) (i : Nat) :=
  if M i then rate r*g i else 0

noncomputable def payL (M : Nat → Prop) (T r : Int) (a u : Harbor.Seq) (i : Nat) :=
  if M i then half T r (a (i+1)) (u (i+1)) (a i) else 0
noncomputable def payR (M : Nat → Prop) (T r : Int) (a u : Harbor.Seq) (i : Nat) :=
  if M (i+3) then half T r (a (i+3)) (u (i+3)) (a (i+4)) else 0
noncomputable def payN (M : Nat → Prop) (T r : Int) (a u : Harbor.Seq) (i : Nat) :=
  if M i then E T r a u i else if M (i+3) then E T r a u i/2 else 0
noncomputable def payD (M : Nat → Prop) (T r : Int) (a u : Harbor.Seq) (i : Nat) :=
  if M (i+3) then E T r a u (i+1) else if M i then E T r a u (i+1)/2 else 0

-- The four possible claims on the edge from n+3 to n+4.
theorem assign (w : Apart M) (bc : Covers T r a M) (s : Word T r a u) (n : Nat) :
    payL M T r a u (n+3)+payN M T r a u (n+2)+payD M T r a u (n+1)+payR M T r a u n ≤ E T r a u (n+2) := by
  have h1 := w (n+1)
  have h2 := w (n+2)
  have h5 := w (n+4)
  have h3 := w (n+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2 h3 h5
  by_cases h : M (n+3)
  · have h4 := h3 h
    have l1 : ¬M (n+1) := fun f => (h1 f).2 h
    have l2 : ¬M (n+2) := fun f => (h2 f).1 h
    simp only [payL,payN,payD,payR,Nat.add_assoc,Nat.reduceAdd,ite_eq_left h,
      ite_eq_right l1,ite_eq_right l2,ite_eq_right h4.1,ite_eq_right h4.2,E,edge]
    grind
  have e : 0≤E T r a u (n+2) := unmarked s.hr (s.hu (n+2)) (s.hu (n+3)) (fun b => h (bc _ b))
    (pair s (n+2)) (s.ha _) (s.ha _)
  simp only [payL,payN,payD,payR,Nat.add_assoc,Nat.reduceAdd,ite_eq_right h]
  grind

end E612.Bridge
