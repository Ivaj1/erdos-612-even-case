import RoundGap
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

def span (k m : Nat) := 3*k+(m+4)
structure Block (r : Int) (a : Ledger.Seq) (i k m : Nat) : Prop where
  stalk : chain r a i k
  gap : Hole r a (i+3*k) m

theorem front (s : Word r a u) (l : mark r a i) (t : mark r a (i+n))
    (p : 0<n) (off : ¬mark r a (i+n-3)) :
    ∃ k m, span k m≤n ∧ Block r a i k m := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    obtain ⟨b,c⟩ := apart s i l
    have sz : 4≤n := by
      by_cases y : n=1 ∨ n=2 ∨ n=3
      · rcases y with y|y|y
        · rw [y] at t;exact (b t).elim
        · rw [y] at t;exact (c t).elim
        · subst n;rw [show i+3-3=i by omega] at off;exact (off l).elim
      omega
    by_cases f : mark r a (i+3)
    · have e := ih (n-3) (by omega) f (by rw [show i+3+(n-3)=i+n by omega];exact t)
        (by omega) (by rw [show i+3+(n-3)=i+n by omega];exact off)
      obtain ⟨k,m,b1,g,h⟩ := e
      refine ⟨k+1,m,by unfold span at *;omega,?_,?_⟩
      · intro j y
        cases j with
        | zero => simpa
        | succ j =>
          rw [show i+3*(j+1)=i+3+3*j by omega]
          exact g j (by omega)
      rw [show i+3*(k+1)=i+3+3*k by omega]
      exact h
    have ex : ∃ j, j<n+1 ∧ (0<j ∧ mark r a (i+j)) := ⟨n,by omega,p,t⟩
    obtain ⟨v,w,d1,d2,⟨d3,d4⟩,_,no,_⟩ := firstLast ex
    have d5 : 4≤v := by
      by_cases y : v=1 ∨ v=2 ∨ v=3
      · rcases y with y|y|y
        · rw [y] at d4;exact (b d4).elim
        · rw [y] at d4;exact (c d4).elim
        · rw [y] at d4;exact (f d4).elim
      omega
    refine ⟨0,v-4,by unfold span;omega,?_,?_⟩
    · intro j y;rw [show i+3*j=i by omega];exact l
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨l,by rw [show v-4+4=v by omega];exact d4,fun j pj h e => no j (by omega) ⟨pj,e⟩⟩

theorem rotateSum (s : Word r a u) (pa : HalfCore.per n a) (i : Nat) :
    rent u i n=3*(HalfCore.total a 0 n-9*r*(n:Int)) := by
  rw [congruent s,HalfCore.around pa]
  unfold twist diff
  rw [show i+n+1=i+1+n by omega,pa,pa];omega

def fresh (r : Int) (a : Ledger.Seq) (i : Nat) := ∃ j, i=j+3 ∧ ¬mark r a j

theorem piece (s : Word r a u) (F : Ledger.Seq) (pre : fresh r a i)
    (l : mark r a i) (t : mark r a (i+n)) (off : ¬mark r a (i+n-3))
    (bad : 4*rent u i n < F (i+n)-F i) :
    ∃ j k m, span k m≤n ∧ Block r a j k m ∧ fresh r a j ∧
      4*rent u j (span k m)<F (j+span k m)-F j := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    have pos : 0<n := by
      by_cases e : n=0
      · subst n;simp [rent,HalfCore.total] at bad
      omega
    obtain ⟨k,m,b,v⟩ := front s l t pos off
    by_cases h : 4*rent u i (span k m)<F (i+span k m)-F i
    · exact ⟨i,k,m,b,v,pre,h⟩
    have start : mark r a (i+span k m) := by
      unfold span;rw [←Nat.add_assoc];exact v.gap.finish
    have fin : i+span k m+(n-span k m)=i+n := by omega
    have z := splice u i (span k m) (n-span k m)
    rw [show span k m+(n-span k m)=n by omega] at z
    have ff : fresh r a (i+span k m) := by
      refine ⟨i+3*k+(m+1),by unfold span;omega,?_⟩
      exact v.gap.middle _ (by omega) (by omega)
    have d := ih (n-span k m) (by unfold span at *;omega) ff start (by rw [fin];exact t)
      (by rw [fin];exact off) (by rw [fin];omega)
    obtain ⟨j,k',m',a1,a2,a3⟩ := d
    exact ⟨j,k',m',by omega,a2,a3⟩

theorem findBlock (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (d : HalfCore.per n a) (c : HalfCore.per n u)
    (F : Ledger.Seq) (fp : HalfCore.per n F)
    (bad : HalfCore.total a 0 n<9*r*n) :
    ∃ j k m, span k m≤n ∧ Block r a j k m ∧ fresh r a j ∧
      4*rent u j (span k m)<F (j+span k m)-F j := by
  obtain ⟨s⟩ := Spine.scaleExists hr
  obtain ⟨i,l,m,t,b⟩ := Spine.fromChecks s hr ha hu tr cc d c bad
  have v := Balance.fromPhysical hr ha hu tr cc
  have h : mark r a (i+3) := by simpa using b.route.middle 0 (by omega)
  have pd (j : Nat) : mark r a (j+n) ↔ mark r a j := by
    unfold mark;rw [show j+n+1=j+1+n by omega,d (j+1),d j]
  apply piece v F ⟨i,rfl,b.route.start⟩ h ((pd _).2 h)
  · rw [show i+3+n-3=i+n by omega,pd]
    exact b.route.start
  rw [rotateSum v d,fp]
  omega
end E612.Spacing
