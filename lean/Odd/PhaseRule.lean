import Odd.PhaseBox
import Odd.BalancedCycle
/-! Fix the excesses and the pivot integers. The three-layer inequalities
become lower and upper bounds on individual widths. Index i refers to the
triple starting at i, so m i is the pivot of layer i+1. -/
namespace E612.Odd.Phase
open Scalar Palette
variable {k d n i : ℕ} {a u m : ℕ → ℕ}

def bound (k : ℕ) (u m : ℕ → ℕ) (i p : ℕ) : ℕ :=
  m i*u (i+1)+(k-m i)*p

def row (k : ℕ) (a u m : ℕ → ℕ) (i : ℕ) :=
  m i ≤ k ∧ a (i+1) ≤ m i*u (i+1) ∧
  a (i+1)+a i ≤ bound k u m i (u i) ∧
  a (i+1)+a (i+2) ≤ bound k u m i (u (i+2)) ∧
  a (i+1)+a i+a (i+2) ≤ bound k u m i (u i+u (i+2))

def Fits (k d n : ℕ) (a u m : ℕ → ℕ) :=
  Word k d n a u ∧ ∀ i, row k a u m i

theorem canonical (h : Word k d n a u) :
    ∃ m, Function.Periodic m n ∧ Fits k d n a u m := by
  let m (i) := (a (i+1)-1)/u (i+1)+1
  refine ⟨m,?_,h,?_⟩
  · intro i;unfold m;rw [show i+n+1=i+1+n by omega,h.pa _,h.pu _]
  intro i
  have e : m i ≤ k ∧ a (i+1)+(a i-(k-m i)*u i)+(a (i+2)-(k-m i)*u (i+2)) ≤
      m i*u (i+1) := h.contacts i
  unfold row bound
  rw [Nat.mul_add]
  omega

def capOK (k D : ℕ) (u m : ℕ → ℕ) :=
  ∀ i, m i ≤ k ∧ D + u (i+1) ≤ bound k u m i (u i + u (i+2))

def low (k D : ℕ) (u m : ℕ → ℕ) (i : ℕ) : ℕ :=
  max 1 (max (D+u (i+1)-bound k u m i (u i))
             (D+u (i+3)-bound k u m (i+2) (u (i+4))))
def high (u m : ℕ → ℕ) (i : ℕ) := m (i+1)*u (i+2)

theorem bands (h : Fits k d n a u m) :
    capOK k d u m ∧ ∀ i, low k d u m i ≤ a (i+2) ∧ a (i+2) ≤ high u m i := by
  constructor
  · intro i
    refine ⟨(h.2 i).1,?_⟩
    rw [← h.1.eq,add_comm (a i)]
    exact (h.2 i).2.2.2.2
  intro i
  have x := (h.2 i).2.2.1
  have y : a (i+3)+a (i+4) ≤ bound k u m (i+2) (u (i+4)) := (h.2 (i+2)).2.2.2.1
  have e := h.1.eq i
  have f : a (i+2)+a (i+3)+a (i+4)=d+u (i+3) := h.1.eq (i+2)
  have p := h.1.live (i+2)
  exact ⟨by unfold low;omega,(h.2 (i+1)).2.1⟩

theorem of_bands (hn : 3 ≤ n) (pa : Function.Periodic a n) (pu : Function.Periodic u n)
    (pm : Function.Periodic m n) (pos : ∀ i, 0 < u i)
    (eq : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1)) (caps : capOK k d u m)
    (le : ∀ i, low k d u m i ≤ a (i+2) ∧ a (i+2) ≤ high u m i) :
    Fits k d n a u m := by
  have live (i : ℕ) : 0 < a i := by
    have e := (le (i+(n-2))).1
    rw [show i+(n-2)+2=i+n by omega,pa i] at e
    unfold low at e;omega
  have all (i : ℕ) : row k a u m i := by
    have up := (le (i+(n-1))).2
    unfold high at up
    rw [show i+(n-1)+1=i+n by omega,show i+(n-1)+2=i+1+n by omega,
      pa _,pm _,pu _] at up
    refine ⟨(caps i).1,up,?_,?_,?_⟩
    · have q := (le i).1
      have := eq i
      unfold low at q;omega
    · have q := (le (i+(n-2))).1
      unfold low at q
      have e : d + u (i+(n-2)+3) - bound k u m (i+(n-2)+2) (u (i+(n-2)+4)) ≤
          a (i+(n-2)+2) := by omega
      unfold bound at e
      rw [show i+(n-2)+2=i+n by omega,show i+(n-2)+3=i+1+n by omega,
        show i+(n-2)+4=i+2+n by omega,show i+n+1=i+1+n by omega,pu _,pu _,pm _,pa _] at e
      have := eq i
      unfold bound
      omega
    rw [add_comm (a (i+1)),eq i];exact (caps i).2
  exact ⟨⟨by omega,pa,pu,live,pos,eq,fun i => ⟨m i,all i⟩⟩,all⟩
end E612.Odd.Phase
