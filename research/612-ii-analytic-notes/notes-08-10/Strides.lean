import Cycle
namespace E612.Spine
open Seams Ledger Mixed Charges
open scoped Classical
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r : Int} {a u : Ledger.Seq} {i j k n l : Nat}

open Cycle
variable {h : Nat → Rat} {b : Nat → Prop}

def walk (h : Nat → Rat) (i n : Nat) := sum n (fun j => h (i+3*j))
theorem empty (h : Nat → Rat) (i : Nat) : walk h i 0=0 := by simp [walk,sum]
theorem more (h : Nat → Rat) (i n : Nat) :
    walk h i (n+1)=walk h i n+h (i+3*n) := Cycle.succ _ _
theorem join (h : Nat → Rat) (i j k : Nat) :
    walk h i (j+k)=walk h i j+walk h (i+3*j) k := by
  induction k with
  | zero => rw [Nat.add_zero,empty];grind
  | succ k ih =>
    rw [←Nat.add_assoc,more,ih,more,show i+3*(j+k)=i+3*j+3*k by omega];grind
theorem head (h : Nat → Rat) (i n : Nat) :
    walk h i (n+1)=h i+walk h (i+3) n := by
  rw [show n+1=1+n by omega,join,more h i 0,empty];simp;grind
theorem sweep (p : Period n h) (k : Nat) :
    sum n (fun i => walk h i k)=(k:Rat)*sum n h := by
  induction k with
  | zero => simp [empty,Cycle.const]
  | succ k ih =>
    simp only [more]
    rw [Cycle.add,ih,rotate p];grind

theorem orbit (p : Period n h) (bad : sum n h<0) :
    ∃ i, walk h i n<0 := by
  have k : 0<n := by
    by_cases j : n=0
    · subst n;simp [sum] at bad
    omega
  apply Classical.byContradiction
  intro f
  have s : sum n (fun _ => (0:Rat))≤sum n (fun i => walk h i n) := by
    apply Cycle.le
    intro i
    have : ¬walk h i n<0 := fun v => f ⟨i,v⟩
    grind
  rw [Cycle.const,sweep p] at s
  have hp : 0<(n:Rat) := by exact_mod_cast k
  have := Rat.mul_pos hp (show 0< -sum n h by grind)
  grind

theorem shift (p : Period n h) (i k : Nat) :
    walk h (i+3*k) n=walk h i n := by
  have a : Period n (fun j => h (i+3*j)) := by
    intro j; dsimp
    rw [show i+3*(j+n)=i+3*j+n+n+n by omega,p,p,p]
  have t := rotate a k
  unfold walk
  simpa only [show ∀ j:Nat, i+3*(j+k)=i+3*k+3*j by intros;omega] using t

theorem short (l : ¬b i) (r : ¬b (i+3*n)) (bad : walk h i n<0) :
    ∃ j k, ¬b j ∧ ¬b (j+3*k) ∧ (∀ t, 0<t → t<k → b (j+3*t)) ∧ walk h j k<0 ∧ k≤n := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases k : ∀ t, 0<t → t<n → b (i+3*t)
    · exact ⟨i,n,l,r,k,bad,by omega⟩
    simp only [Classical.not_forall] at k
    obtain ⟨t,ht,tn,nt⟩ := k
    by_cases d : walk h i t<0
    · obtain ⟨a,v,f,g,z,u,y⟩ := ih t tn l nt d
      exact ⟨a,v,f,g,z,u,by omega⟩
    rw [show n=t+(n-t) by omega,join] at bad
    rw [show i+3*n=i+3*t+3*(n-t) by omega] at r
    obtain ⟨a,v,f,g,z,u,y⟩ := ih (n-t) (by omega) nt r (by grind)
    exact ⟨a,v,f,g,z,u,by omega⟩

end E612.Spine
