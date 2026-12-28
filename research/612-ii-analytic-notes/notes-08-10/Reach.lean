import Duration
namespace E612.Spine
open Seams Ledger Mixed Charges
open scoped Classical
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r : Int} {a u : Ledger.Seq} {i j k n l : Nat}


def units (u : Ledger.Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => u (i+1)+u (i+2)+u (i+3)-27+units u (i+3) k

def diff (a : Ledger.Seq) (i : Nat) := a (i+1)-a i

theorem moment (w : Word r a u) (i k : Nat) :
    3*totalC r u i k=(3*r-1)*units u i k+diff a (i+3*k)-diff a i := by
  induction k generalizing i with
  | zero => simp [units,totalC]
  | succ k ih =>
    have h := ih (i+3)
    have v := w.triple i;have t := w.triple (i+1); have d := w.triple (i+2)
    simp only [totalC,cost,units,diff,Nat.add_assoc,Nat.reduceAdd] at v t d h ⊢
    rw [show i+3*(k+1)=i+(3+3*k) by omega]
    grind

theorem speed (w : Word r a u) (b : chain r a i l) (h : light u i l) :
    15*(l:Int) ≤ diff a i-diff a (i+3*l)+7*units u i l := by
  induction l generalizing i with
  | zero => simp [units]
  | succ l ih =>
    obtain ⟨x,y,z⟩ := peel b
    have t := cut w x y
    have j := sum_pair t
    have m := minimum_cap t
    have e := t.left; have f := t.right
    have d : 27≤u (i+1)+u (i+2)+u (i+3) := by simpa using h 0 (by omega)
    have near : 29=u (i+1)+u (i+2)+u (i+3) → 11≤u (i+2) := by
      intro p
      by_cases lo : u (i+2)≤10
      · have := lowSum t (by omega);omega
      omega
    have near2 : 30=u (i+1)+u (i+2)+u (i+3) → 8≤u (i+2) := by
      intro p
      by_cases lo : u (i+2)≤10
      · have := lowSum t (by omega);omega
      omega
    have q := ih z (by
      intro k v
      rw [show i+3+3*k=i+3*(k+1) by omega]
      exact h (k+1) (by omega))
    rw [show i+3*(l+1)=i+3+3*l by omega,units]
    unfold diff at q ⊢
    rw [show i+3+1=i+4 by omega] at q
    omega

def brief (r : Int) (u : Ledger.Seq) (i l : Nat) : Prop :=
  0<l ∧ 30*(l:Int)≤31*r+47 ∧ 8*units u i l≤7*r+29

theorem lengthL (w : Word r a u) (s : Scale r) (b : chain r a i l)
    (h : light u i l) (g : gate r a (i+3*l)) (e : lossL s a u i l<0) :
    brief r u i l ∧ 0<diff a (i+3*l) ∧ ¬gate r a i := by
  have m : lit r (a (i+1)) (a i) := by simpa [mark] using b 0 (by omega)
  have pos := w.ha i
  have v := outsideL w s b e
  have ne : 0<l := by
    by_cases p : l=0
    · subst l;simp only [Nat.mul_zero,Nat.add_zero] at g;exact False.elim (v g)
    omega
  have j := shortSide s w.hr (w.ha _) (w.ha _) (w.ha _) (w.ha _) m g (plain w b h)
    (moment w i l) (by unfold lossL height at e;omega)
  have y := speed w b h
  unfold diff lit at *
  exact ⟨⟨ne,by omega,j.2.1⟩,by omega,v⟩

theorem lengthR (w : Word r a u) (s : Scale r) (b : chain r a i l)
    (h : light u i l) (g : gate r a i) (e : lossR s a u i l<0) :
    brief r u i l ∧ diff a i<0 ∧ ¬gate r a (i+3*l) := by
  have m : lit r (a (i+3*l)) (a (i+3*l+1)) := by
    have := b l (by omega)
    unfold mark lit at *;omega
  have pos := w.ha (i+3*l+1)
  have v := outsideR w s b e
  have ne : 0<l := by
    by_cases p : l=0
    · subst l;simp only [Nat.mul_zero,Nat.add_zero] at v;exact False.elim (v g)
    omega
  have bg : band r (a i) (a (i+1)) := by unfold gate band at *;omega
  have j := shortSide s w.hr (w.ha _) (w.ha _) (w.ha _) (w.ha _) m bg (reflect (plain w b h))
    (J:=units u i l) (by have := moment w i l;unfold diff at *;omega)
    (by rw [oddT s (a (i+1)) (a i)];unfold lossR height at e;omega)
  have y := speed w b h
  unfold diff lit at *
  exact ⟨⟨ne,by omega,j.2.1⟩,by omega,v⟩
end E612.Spine
