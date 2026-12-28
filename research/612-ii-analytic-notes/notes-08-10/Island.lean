import Hinge
namespace E612.Spine
open Seams Ledger Mixed Charges
open scoped Classical
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r : Int} {a u : Ledger.Seq} {i j k n l : Nat}

open Cycle

theorem move3 {α : Type} {g : Nat → α} (p : Period n g) (i : Nat) : g (i+3*n)=g i := by
  rw [show i+3*n=i+n+n+n by omega,p,p,p]

theorem closed (w : Word r a u) (s : Scale r) (d : Period n a) (h : chain r a i n) :
    0≤walk (claim r a u) i n := by
  have p : Period n (height s a) := by
    intro i
    unfold height
    rw [d,show i+n+1=i+1+n by omega,d]
  have g := travel w s h
  rw [move3 p] at g
  have hp := s.pos
  have j : 0≤totalC r u i n := by
    apply Int.le_of_mul_le_mul_left _ (show 0<48*s.M by omega)
    omega
  have t := Rat.intCast_le_intCast.mpr j
  have e := Rat.mul_nonneg (scaling w.hr).2.2 (show 0≤12*(totalC r u i n:Rat) by grind)
  have := made w h
  grind

structure Island (r : Int) (a : Ledger.Seq) (i k : Nat) : Prop where
  start : ¬mark r a i
  middle : chain r a (i+3) k
  finish : ¬mark r a (i+3+3*k+3)

theorem acts (w : Word r a u) (h : Island r a i k) :
    Charges.rate r*(debit r a u (i+3) k:Rat) ≤ walk (claim r a u) i (k+2) := by
  have t := made w h.middle
  have x := bottom w i
  have z := bottom w (i+3+3*k)
  have l : mark r a (i+3) := by simpa using h.middle 0 (by omega)
  have r' := h.middle k (by omega)
  simp only [lower,ite_eq_right h.start,ite_eq_left l] at x
  simp only [lower,ite_eq_left r',ite_eq_right h.finish] at z
  rw [head,more]
  unfold debit
  rw [show i+3+1=i+4 by omega]
  grind

theorem debitNeg (w : Word r a u) (h : Island r a i k)
    (e : walk (claim r a u) i (k+2)<0) : debit r a u (i+3) k<0 := by
  have g := acts (u:=u) w h
  by_cases p : 0≤debit r a u (i+3) k
  · have t := Rat.intCast_le_intCast.mpr p
    have := Rat.mul_nonneg (scaling w.hr).2.2 (show 0≤(debit r a u (i+3) k:Rat) by grind)
    grind
  omega

theorem extract (w : Word r a u) (s : Scale r) (d : Period n a) (c : Period n u)
    (bad : sum n (widths a)<(n:Rat)*9*r) :
    ∃ i k, k+2≤n ∧ Island r a i k ∧ walk (claim r a u) i (k+2)<0 ∧ debit r a u (i+3) k<0 := by
  have hp := (account w d c).1
  obtain ⟨i,e⟩ := orbit hp (badSum w d c bad)
  have go : ¬chain r a i n := by
    intro h;have := closed (u:=u) w s d h;grind
  unfold chain at go
  simp only [Classical.not_forall] at go
  obtain ⟨t,k,g⟩ := go
  have b : ¬mark r a (i+3*t+3*n) := by
    have h : Period n (mark r a) := by intro i;unfold mark;rw [d,show i+n+1=i+1+n by omega,d]
    rw [move3 h];exact g
  rw [←shift hp i t] at e
  obtain ⟨j,l,v,f,m,bad',l'⟩ := short g b e
  cases l with
  | zero => rw [empty] at bad';grind
  | succ l =>
    cases l with
    | zero =>
      have u0 := bottom w j
      simp only [show j+3*1=j+3 by omega] at f
      simp only [lower,ite_eq_right v,ite_eq_right f] at u0
      rw [more,empty] at bad';simp only [Nat.mul_zero,Nat.add_zero] at bad';grind
    | succ l =>
      have t : Island r a j l := by
        refine ⟨v,?_,?_⟩
        · intro a' u'
          rw [show j+3+3*a'=j+3*(a'+1) by omega]
          exact m (a'+1) (by omega) (by omega)
        rw [show j+3+3*l+3=j+3*(l+2) by omega]
        exact f
      exact ⟨j,l,l',t,bad',debitNeg w t bad'⟩

end E612.Spine
