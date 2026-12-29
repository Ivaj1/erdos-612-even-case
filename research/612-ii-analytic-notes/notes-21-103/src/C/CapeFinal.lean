import CapePay
import HalfCore
namespace E612.Cape
open E612.Cycle
open Bridge
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r A B : Int} {a u : Harbor.Seq} {n : Nat}
def mark (r : Int) (a : Harbor.Seq) (i : Nat) := lit r (a (i+1)) (a i)
def price (r : Int) (a : Harbor.Seq) (i : Nat) := -(tent r (a (i+1)) (a i):Rat)/471240000

theorem select (hr : 100≤r) (s : Harbor.Word 7 r a u) (d : Period n a) :
    Apart (mark r a) ∧ Covers 7 r a (mark r a) ∧ Period n (mark r a) := by
  refine ⟨?_,?_,?_⟩
  · intro i b
    have := s.triple i
    have := s.hu i
    have := s.triple (i+1)
    have := s.hu (i+1)
    unfold mark lit at *
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega
  · intro i b
    have := s.ha i;have := s.ha (i+1)
    unfold Harbor.mark Harbor.lit at b; unfold mark lit;omega
  intro i;unfold mark;rw [show i+n+1=i+1+n by omega,d,d]

theorem covered (hr : 100≤r) (s : Harbor.Word 7 r a u) :
    Bridge.Terms 7 r a u (mark r a) (price r a) := by
  intro i
  have j := Harbor.pair s i
  have k := Harbor.pair s (i+1)
  have t := s.triple i
  have b := s.triple (i+1)
  have c := s.triple (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c k
  refine ⟨?_,?_,?_⟩
  · intro l f
    have v := mainStep (r:=r) (L:=a i) (x:=a (i+1)) (y:=a (i+2)) (z:=a (i+3))
      (R:=a (i+4)) (p:=u (i+1)) (q:=u (i+2)) (w:=u (i+3))
      ⟨hr,s.ha i,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),by omega,
         by omega,by omega,j,by grind,l,f⟩
    have := Rat.intCast_le_intCast.mpr v
    unfold cost Harbor.cost at *
    unfold price;simp only [Nat.add_assoc,Nat.reduceAdd];grind
  · intro l f
    unfold mark lit at l f
    simp only [Nat.add_assoc,Nat.reduceAdd] at f
    have v := entryPrice (r:=r) (L:=a (i+4)) (x:=a (i+3)) (y:=a (i+2)) (z:=a (i+1))
      (R:=a i) (p:=u (i+3)) (q:=u (i+2)) (w:=u (i+1))
      ⟨hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu (i+2),s.hu (i+1),s.hu i,by omega,
         by omega,by omega,by grind,by grind,by unfold lit;omega,by unfold lit;omega⟩
    rw [symm hr (a i) (a (i+1))] at v
    unfold price;grind
  intro l f
  have v := entryPrice (r:=r) (L:=a i) (x:=a (i+1)) (y:=a (i+2)) (z:=a (i+3))
    (R:=a (i+4)) (p:=u (i+1)) (q:=u (i+2)) (w:=u (i+3))
    ⟨hr,s.ha i,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),by omega,
       by omega,by omega,j,by grind,l,f⟩
  unfold price;simp only [Nat.add_assoc,Nat.reduceAdd];grind

theorem mean (hr : 100≤r) (s : Harbor.Word 7 r a u) (d : Cycle.Period n a) (c : Cycle.Period n u) :
    (n:Rat)*7*r≤Cycle.sum n (Harbor.widths a) := by
  obtain ⟨ap,bc,pm⟩ := select hr s d
  have gp : Period n (price r a) := by
    intro i;unfold price;rw [show i+n+1=i+1+n by omega,d,d]
  exact Bridge.fromTerms s ap bc pm gp (covered hr s) d c

open HalfCore



theorem seven (hr : 100≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=7*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*7*n≤total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 7 r a u :=
    ⟨Or.inl rfl,by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  have h := mean (n:=n) hr a0 pa pu
  have integral (j m : Nat) : Cycle.sum m (fun i => Harbor.widths a (j+i))=(total a j m:Rat) := by
    induction m with
    | zero => simp [Cycle.sum,total]
    | succ m ih =>
      rw [Cycle.succ,ih,join a j m 1]
      simp only [total,Harbor.widths];grind
  have k := integral 0 n
  simp only [Nat.zero_add] at k
  rw [k] at h
  exact Rat.intCast_le_intCast.mp (by grind)

end E612.Cape
