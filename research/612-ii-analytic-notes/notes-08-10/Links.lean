import Cores
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

open Charges Mixed
open scoped Classical

def sumAt (v : Nat → Rat) (i : Nat) : Nat → Rat
  | 0 => 0
  | k+1 => v i + sumAt v (i+1) k
theorem endAt (v : Nat → Rat) (i m : Nat) :
    sumAt v i (m+1)=sumAt v i m+v (i+m) := by
  induction m generalizing i with
  | zero => simp [sumAt];grind
  | succ m ih =>
    rw [sumAt,ih,sumAt,show i+1+m=i+(m+1) by omega]
    grind

def costAll (r : Int) (a u : Ledger.Seq) (i k : Nat) :=
  sumAt (Cycle.body a u r) i k

theorem gross (s : Word r a u) (i k : Nat) :
    costAll r a u i k = Charges.rate r*(4:Rat)*
      (((3*r-1)*rent u i k+diff a (i+k)-diff a i:Int):Rat) := by
  induction k generalizing i with
  | zero => simp [costAll,sumAt,rent,HalfCore.total]
  | succ k ih =>
    have unit : Cycle.body a u r i = Charges.rate r*(4:Rat)*
        (((3*r-1)*(u (i+1)-9)+diff a (i+1)-diff a i:Int):Rat) := by
      have eq : (3*r-1)*(u (i+1)-9)+diff a (i+1)-diff a i=3*(r*u (i+1)-a (i+1)) := by
        have := s.triple i;unfold diff;rw [show i+1+1=i+2 by omega];grind
      rw [eq]
      have := congrArg (fun t : Rat => t*(u (i+1):Rat)) (scaling s.hr).2.1
      unfold Cycle.body U X Charges.rate
      grind
    have rel : rent u i (k+1)=u (i+1)-9+rent u (i+1) k := by unfold rent;rw [HalfCore.total];omega
    unfold costAll at *
    rw [sumAt,unit,ih,rel,show i+(k+1)=i+1+k by omega]
    grind

theorem edges (s : Word r a u) (i k : Nat) :
    costAll r a u i (k+1)=Cycle.back a u r i + sumAt (E r a u) i k + Cycle.front a u r (i+k) := by
  have d (i : Nat) : Cycle.body a u r i = Cycle.back a u r i+Cycle.front a u r i :=
    (mass (s.triple i) s.hr (s.hu i)).symm
  induction k generalizing i with
  | zero => simp [costAll,sumAt];rw [d];grind
  | succ k ih =>
    unfold costAll at *
    rw [sumAt,ih,d,sumAt,show i+(k+1)=i+1+k by omega]
    have j : E r a u i=Cycle.front a u r i+Cycle.back a u r (i+1) := rfl
    rw [j];grind

theorem roll (e : Nat → Rat) (i k : Nat) :
    sumAt e i (k+3)=e i+e (i+1)/2+e (i+k+1)/2+e (i+k+2)
      +(sumAt e (i+1) k + sumAt e (i+2) k)/2 := by
  have b := endAt e (i+1) k
  rw [sumAt] at b
  rw [show i+1+k=i+k+1 by omega,show i+1+1=i+2 by omega] at b
  rw [sumAt,endAt,endAt,show i+1+(k+1)=i+k+2 by omega,show i+1+k=i+k+1 by omega]
  grind

structure Hole (r : Int) (a : Ledger.Seq) (i k : Nat) : Prop where
  start : mark r a i
  finish : mark r a (i+(k+4))
  middle : ∀ j, 0<j → j<k+4 → ¬mark r a (i+j)

theorem exactGap (w : Word r a u) (h : Hole r a i k) :
    costAll r a u i (k+4) = claim r a u i+claim r a u (i+k+1)+
      (sumAt (E r a u) (i+1) k+sumAt (E r a u) (i+2) k)/2 := by
  have l := h.start
  have t : mark r a (i+k+1+3) := by rw [show i+k+1+3=i+(k+4) by omega];exact h.finish
  have p := h.middle 3 (by omega) (by omega)
  have q : ¬mark r a (i+k+1) := by rw [show i+k+1=i+(k+1) by omega];exact h.middle _ (by omega) (by omega)
  rw [edges w i (k+3),roll]
  have a1 : claim r a u i = Cycle.back a u r i+E r a u i+E r a u (i+1)/2 := by
    simp only [claim,left,right,near,Ledger.far,ite_eq_left l,ite_eq_right p,Cycle.back];grind
  have a2 : claim r a u (i+k+1) = E r a u (i+k+1)/2+E r a u (i+k+2)+Cycle.front a u r (i+(k+3)) := by
    simp only [claim,left,right,near,Ledger.far,ite_eq_left t,ite_eq_right q,Cycle.front]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    grind
  rw [a1,a2]
  grind
end E612.Spacing
