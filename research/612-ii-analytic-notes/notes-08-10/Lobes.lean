import Island
namespace E612.Spine
open Seams Ledger Mixed Charges
open scoped Classical
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r : Int} {a u : Ledger.Seq} {i j k n l : Nat}

variable {j' m t : Nat}

def dip (u : Ledger.Seq) (i : Nat) := u (i+1)+u (i+2)+u (i+3)<27
def gate (r : Int) (a : Ledger.Seq) (i : Nat) := band r (a (i+1)) (a i)

theorem segment (h : chain r a i k) (e : l+m≤k) : chain r a (i+3*l) m := by
  intro j w
  rw [show i+3*l+3*j=i+3*(l+j) by omega]
  exact h (l+j) (by omega)

theorem force (w : Word r a u) (h : chain r a i k) (e : j<k) (z : dip u (i+3*j)) :
    gate r a (i+3*j) ∧ gate r a (i+3*(j+1)) := by
  obtain ⟨v,g,_⟩ := peel (k:=0) (segment (l:=j) h (by omega))
  have := seedBand (cut w v g) z
  unfold gate
  rw [show i+3*(j+1)=i+3*j+3 by omega,show i+3*j+3+1=i+3*j+4 by omega]
  exact this

theorem firstLast {P : Nat → Prop} (y : ∃ j, j<k ∧ P j) :
    ∃ l m, l≤m ∧ m<k ∧ P l ∧ P m ∧
      (∀ i, i<l → ¬P i) ∧ (∀ i, m<i → i<k → ¬P i) := by
  induction k with
  | zero => obtain ⟨_,v,_⟩ := y;omega
  | succ k ih =>
    by_cases h : ∃ j, j<k ∧ P j
    · obtain ⟨l,m,b,c,g,j,u,v⟩ := ih h
      by_cases f : P k
      · exact ⟨l,k,by omega,by omega,g,f,u,by intros;omega⟩
      refine ⟨l,m,b,by omega,g,j,u,?_⟩
      intro x a b
      by_cases t : x=k
      · subst x;exact f
      exact v x a (by omega)
    obtain ⟨j,b,c⟩ := y
    have e : j=k := by
      by_cases q : j<k
      · exact False.elim (h ⟨_,q,c⟩)
      omega
    subst j
    exact ⟨k,k,by omega,by omega,c,c,fun i f g => h ⟨i,f,g⟩,by intros;omega⟩

structure Span (r : Int) (a u : Ledger.Seq) (i l m t : Nat) : Prop where
  pos : 0<m
  first : dip u (i+3*l)
  last : dip u (i+3*l+3*(m-1))
  gateL : gate r a (i+3*l)
  gateR : gate r a (i+3*l+3*m)
  before : light u i l
  after : light u (i+3*l+3*m) t

theorem split (w : Word r a u) (h : chain r a i k) (z : debit r a u i k<0) :
    ∃ l m t, k=l+m+t ∧ Span r a u i l m t := by
  have f : ∃ j, j<k ∧ dip u (i+3*j) := by
    apply Classical.byContradiction
    intro g
    have l : light u i k := by
      intro j e
      have t : ¬dip u (i+3*j) := fun d => g ⟨j,e,d⟩
      unfold dip at t;omega
    have := plainPaid w h l
    omega
  obtain ⟨l,b,v,e,d,g,u1,u2⟩ := firstLast f
  refine ⟨l,b+1-l,k-(b+1),by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact d
  · rw [show i+3*l+3*(b+1-l-1)=i+3*b by omega];exact g
  · exact (force w h (j:=l) (by omega) d).1
  · rw [show i+3*l+3*(b+1-l)=i+3*(b+1) by omega]
    exact (force w h e g).2
  · intro j t
    have := u1 j t;unfold dip at this;omega
  intro j t
  have x := u2 (b+1+j) (by omega) (by omega)
  rw [show i+3*l+3*(b+1-l)+3*j=i+3*(b+1+j) by omega]
  unfold dip at x;omega

def lossL (s : Scale r) (a u : Ledger.Seq) (i l : Nat) :=
  4*s.M*(reserve r (a (i+1)) (a i)+12*totalC r u i l) - height s a (i+3*l)
def lossR (s : Scale r) (a u : Ledger.Seq) (j t : Nat) :=
  4*s.M*(reserve r (a (j+3*t)) (a (j+3*t+1))+12*totalC r u j t) + height s a j
def profit (s : Scale r) (a u : Ledger.Seq) (j m : Nat) :=
  48*s.M*totalC r u j m+height s a j-height s a (j+3*m)

theorem whole (s : Scale r) (a u : Ledger.Seq) (i l m t : Nat) :
    4*s.M*debit r a u i (l+m+t) =
      lossL s a u i l + profit s a u (i+3*l) m + lossR s a u (i+3*l+3*m) t := by
  unfold debit lossL lossR profit
  rw [concat,concat,show i+3*(l+m)=i+3*l+3*m by omega,show i+3*(l+m+t)=i+3*l+3*m+3*t by omega]
  grind

theorem nonneg (w : Word r a u) (s : Scale r) (h : chain r a i k) : 0≤profit s a u i k := by
  have := travel w s h;unfold profit;omega

theorem outsideL (w : Word r a u) (s : Scale r) (h : chain r a i l)
    (z : lossL s a u i l<0) : ¬gate r a i := by
  intro d
  have b := bound s w.hr (w.ha (i+1)) (w.ha i) d
  have q := travel w s h
  unfold lossL height at *
  grind

theorem outsideR (w : Word r a u) (s : Scale r) (h : chain r a i t)
    (z : lossR s a u i t<0) : ¬gate r a (i+3*t) := by
  intro d
  have b := bound s w.hr (w.ha (i+3*t)) (w.ha (i+3*t+1)) (by unfold gate band at *;omega)
  rw [oddT s (a (i+3*t+1)) (a (i+3*t))] at b
  have q := travel w s h
  unfold lossR height at *
  grind
end E612.Spine
