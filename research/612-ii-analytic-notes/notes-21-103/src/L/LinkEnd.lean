import LinkRun
namespace E612.Link
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {n i k : Nat} {M : Nat → Prop} {F C V W : Nat → Rat}


theorem first (s : ¬segment M i n) :
    ∃ k, k<n ∧ segment M i k ∧ ¬edge M (i+3*k) := by
  induction n with
  | zero => exact False.elim (s (by intro j t;omega))
  | succ n ih =>
    by_cases h : segment M i n
    · refine ⟨n,by omega,h,?_⟩
      intro e;apply s;intro j t
      by_cases u : j<n
      · exact h j u
      rw [show j=n by omega];exact e
    obtain ⟨k,t,p,q⟩ := ih h
    exact ⟨k,by omega,p,q⟩

theorem reached (s : segment M i k) (b : M i) : M (i+3*k) := by
  cases k with
  | zero => exact b
  | succ k =>
    rw [show i+3*(k+1)=i+3*k+3 by omega]
    exact (s k (by omega)).2

theorem entry (m : Period n M) (pos : 0<n) (h : Bal n M C V W)
    (l : ¬M i) (r : M (i+3)) (a : Nat) :
    -W (i+3)≤run M C V (i+3) (n+a) := by
  have s : ¬segment M (i+3) n := by
    intro v
    have j := (v (n-1) (by omega)).1
    rw [show i+3+3*(n-1)=i+n+n+n by omega,m,m,m] at j
    exact l j
  obtain ⟨k,t,v,d⟩ := first s
  have last := reached v r
  have z : ¬M (i+6+3*k) := by
    intro b;apply d
    exact ⟨last,by rw [show i+3+3*k+3=i+6+3*k by omega];exact b⟩
  have := h.2 i k t l r v z
  rw [show n+a=k+((n+a-k-1)+1) by omega,follow v,run.eq_2 (i:=i+3+3*k),ite_eq_right d]
  grind

noncomputable def total (M : Nat → Prop) (C V : Nat → Rat) (n i : Nat) :=
  sum n (fun j => run M C V i (n+j))

theorem compare (m : Period n M) (c : Period n C) (v : Period n V)
    (h : Bal n M C V W) (e : edge M i) :
    total M C V n i-total M C V n (i+3) ≤ (n:Rat)*C i := by
  have tr := one (fun j => run M C V i (n+j)) n
  have eq : (fun j => run M C V i (n+(j+1))) =
      fun j => C i+run M C V (i+3) (n+j) := by
    funext j
    rw [show n+(j+1)=n+j+1 by omega,run,ite_eq_left e]
  dsimp only [Nat.add_zero] at tr
  rw [eq,add,const] at tr
  have := stabilise m c v h i
  unfold total;grind

theorem outside (pos : 0<n) (e : ¬edge M i) :
    total M C V n i=(n:Rat)*V i := by
  have eq : (fun j => run M C V i (n+j))=fun _ => V i := by
    funext j
    rw [show n+j=n+j-1+1 by omega,run,ite_eq_right e]
  unfold total;rw [eq,const]
end E612.Link
