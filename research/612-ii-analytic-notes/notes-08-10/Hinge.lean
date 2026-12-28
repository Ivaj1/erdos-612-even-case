import Actual
import Strides
namespace E612.Spine
open Seams Ledger Mixed Charges
open scoped Classical
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r : Int} {a u : Ledger.Seq} {i j k n l : Nat}


def totalC (r : Int) (u : Ledger.Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => cost r (u (i+1)) (u (i+2)) (u (i+3))+totalC r u (i+3) n

def chain (r : Int) (a : Ledger.Seq) (i k : Nat) := ∀ t, t≤k → mark r a (i+3*t)
def light (u : Ledger.Seq) (i k : Nat) :=
  ∀ t, t<k → 27≤u (i+3*t+1)+u (i+3*t+2)+u (i+3*t+3)
def height (s : Scale r) (a : Ledger.Seq) (i : Nat) := T s (a (i+1)) (a i)

theorem cut (s : Word r a u) (h : mark r a i) (g : mark r a (i+3)) :
    Step r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) := by
  have e := s.triple i; have b := s.triple (i+1); have c := s.triple (i+2)
  have m := pair s i; have n := pair s (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c n
  exact ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),
    b,by omega,by omega,m,by grind,h,g⟩

theorem peel (v : chain r a i (k+1)) :
    mark r a i ∧ mark r a (i+3) ∧ chain r a (i+3) k := by
  refine ⟨by simpa using v 0 (by omega),by simpa using v 1 (by omega),?_⟩
  intro t e
  rw [show i+3+3*t=i+3*(t+1) by omega]
  exact v (t+1) (by omega)

theorem concat (r : Int) (u : Ledger.Seq) (i j k : Nat) :
    totalC r u i (j+k)=totalC r u i j+totalC r u (i+3*j) k := by
  induction j generalizing i with
  | zero => simp [totalC]
  | succ j ih =>
    rw [show j+1+k=j+k+1 by omega,totalC,ih,show i+3*(j+1)=i+3+3*j by omega]
    simp only [totalC]; omega

theorem travel (w : Word r a u) (s : Scale r) (h : chain r a i k) :
    height s a (i+3*k)-height s a i≤48*s.M*totalC r u i k := by
  induction k generalizing i with
  | zero => simp [totalC]
  | succ k ih =>
    obtain ⟨l,f,t⟩ := peel h
    have b := one s (cut w l f)
    have e := ih t
    unfold height at *
    rw [show i+3*(k+1)=i+3+3*k by omega,totalC]
    rw [show i+3+1=i+4 by omega] at e
    grind

theorem made (w : Word r a u) (h : chain r a i k) :
    Charges.rate r*(12*(totalC r u i k:Rat)) ≤ walk (claim r a u) i k := by
  induction k generalizing i with
  | zero => rw [empty];simp [totalC]
  | succ k ih =>
    obtain ⟨l,f,t⟩ := peel h
    have b := bottom w i
    simp only [lower,ite_eq_left l,ite_eq_left f] at b
    have e := ih t
    rw [head,totalC]
    grind

theorem plain (w : Word r a u) (h : chain r a i k) (e : light u i k) :
    Mixed.Path r (a (i+1)) (a i) (a (i+3*k+1)) (a (i+3*k)) (totalC r u i k) := by
  induction k generalizing i with
  | zero => simp only [totalC,Nat.mul_zero,Nat.add_zero]; exact .nil _ _
  | succ k ih =>
    obtain ⟨l,f,t⟩ := peel h
    rw [totalC,show i+3*(k+1)=i+3+3*k by omega]
    have m : light u (i+3) k := by
      intro j d
      rw [show i+3+3*j=i+3*(j+1) by omega]
      exact e (j+1) (by omega)
    have d := ih t m
    rw [show i+3+1=i+4 by omega] at d
    exact .cons ⟨cut w l f,by simpa using e 0 (by omega),fun _ => exactSide w i⟩ d

def debit (r : Int) (a u : Ledger.Seq) (i k : Nat) :=
  reserve r (a (i+1)) (a i)+12*totalC r u i k+reserve r (a (i+3*k)) (a (i+3*k+1))

theorem plainPaid (w : Word r a u) (h : chain r a i k) (e : light u i k) : 0≤debit r a u i k :=
  Mixed.compensation w.hr (plain w h e) (w.ha _) (w.ha _) (w.ha _) (w.ha _)
    (by simpa [mark] using h 0 (by omega)) (h k (by omega))

theorem paired (w : Word r a u) (s : Scale r) (h : chain r a i k)
    (l : band r (a (i+1)) (a i)) (f : band r (a (i+3*k+1)) (a (i+3*k))) :
    0≤debit r a u i k := by
  have g := travel w s h
  have j := bound s w.hr (w.ha _) (w.ha _) l
  have t := bound s w.hr (w.ha (i+3*k)) (w.ha (i+3*k+1)) (by unfold band at *;omega)
  rw [oddT s (a (i+3*k+1)) (a (i+3*k))] at t
  have hp := s.pos
  apply Int.le_of_mul_le_mul_left _ (show 0<4*s.M by omega)
  unfold debit
  unfold height at *
  grind
end E612.Spine
