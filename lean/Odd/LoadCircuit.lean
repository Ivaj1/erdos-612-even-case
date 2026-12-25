import Odd.CompactLoads
import Odd.ShortCircuit

/-! Extract a short cyclic word of actual layers from failure of the
diameter bound. No assumption on reachability of compressed states. -/
namespace E612.Odd.Loads
open Erdos612 Finset Palette Circuit
variable {r t d n : ℕ}

def limit (d t : ℕ) := (2*d+1)*(d+1)^2*(6*t+1)

def Witness (r t d n : ℕ) (F : ℕ → Letter d) :=
  0 < n ∧ Function.Periodic F n ∧ (∀ i, Legal (2*r) (F i) (F (i+1)) (F (i+2))) ∧
  (∑ i ∈ range n, mass (2*r) (F i)) < r*t*n

theorem extract {x : ℕ → State d t} (hr : 0 < r) (hd : d ≤ 3*r*t)
    (w : loop (step (2*r)) (fun x => sizeOfRow (2*r) x.1) (r*t) n x) :
    Witness r t d n (fun i => (x i).1) := by
  obtain ⟨pos,per,ok,h⟩ := w
  refine ⟨pos,fun i => congrArg Prod.fst (per i),?_,?_⟩
  · intro i
    apply (state_step hr hd _ _ _).mp
    rw [← (ok i).1]
    exact (ok (i+1)).2
  · simpa only [mass_eq] using h

theorem of_no_witness (hr : 2 ≤ r) (ht : 0 < t) (eq : d=t*(3*r-1))
    (none : ¬∃ n ≤ limit d t, ∃ F, Witness r t d n F) : Claim r d := by
  have hd : d ≤ 3*r*t := by rw [eq,mul_comm t]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have no : ¬∃ n ≤ Fintype.card (State d t), ∃ x : ℕ → State d t,
      loop (step (2*r)) (fun x => sizeOfRow (2*r) x.1) (r*t) n x := by
    rintro ⟨n,le,x,w⟩
    rw [vertices] at le
    exact none ⟨n,le,_,extract (by omega) hd w⟩
  let M := r*t * Fintype.card (State d t)
  refine ⟨(M:ℝ)/(↑(r*t:ℕ):ℝ),?_⟩
  intro V _ G _ hc hcl hδ
  classical
  obtain ⟨x,y,w,hw,hgeo⟩ := exists_diametral_walk G hc
  let q (i : ℕ) := state (2*r) t (letter G x d i) (letter G x d (i+1))
  have ok : ∀ i < G.diam+1, step (2*r) (q i) (q (i+1)) := by
    intro i hi
    refine ⟨rfl,(state_step (by omega) hd _ _ _).mpr ?_⟩
    apply bfs_legal G x hcl hδ (by rw [eq]; exact Nat.mul_pos ht (by omega))
    exact bfsLayer_nonempty_of_diametral w hw hgeo (by omega)
  have bound := Circuit.bounded no ok
  have small : ∑ i ∈ range (G.diam+1), sizeOfRow (2*r) (q i).1 ≤ Fintype.card V := by
    rw [← sum_bfsLayer_card hc x]
    apply sum_le_sum
    intro i _
    change sizeOfRow (2*r) (letter G x d (i+1)) ≤ _
    rw [← mass_eq]
    simpa only [letter,size,bfsPrevLayer_succ] using
      cost_le (size G x (i+1)) (slack G x d (i+1)) d (2*r)
  have con : r*t*G.diam ≤ Fintype.card V + M :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (bound.trans (Nat.add_le_add_right small _))
  have hp : (0:ℝ) < (↑(r*t : ℕ):ℝ) := by positivity
  rw [eq,factor hr ht,← add_div,le_div_iff₀ hp,mul_comm]
  exact_mod_cast con

theorem witness_of_failure (hr : 2 ≤ r) (ht : 0 < t) (eq : d=t*(3*r-1))
    (bad : ¬Claim r d) : ∃ n ≤ limit d t, ∃ F, Witness r t d n F :=
  by_contra fun e => bad (of_no_witness hr ht eq e)

theorem failure_of_witness (hr : 2 ≤ r) (ht : 0 < t) (eq : d=t*(3*r-1))
    {F : ℕ → Letter d} (w : Witness r t d n F) : ¬Claim r d := by
  subst d
  rintro good
  obtain ⟨g,hg⟩ := (exact_iff hr ht).mp good
  obtain ⟨_,per,ok,small⟩ := w
  let q (i : ℕ) := (g (F i) (F (i+1))).val
  let a (i : ℕ) := mass (2*r) (F i)
  have pq : Function.Periodic q n := by
    intro i
    unfold q
    rw [per i,show i+n+1=i+1+n by omega,per (i+1)]
  have pa : Function.Periodic a n := fun i => congrArg (mass (2*r)) (per i)
  have sum : ∑ i ∈ range n, (q i+r*t) ≤ ∑ i ∈ range n, (a (i+1)+q (i+1)) :=
    sum_le_sum fun i _ => hg _ _ _ (ok i)
  rw [sum_add_distrib,sum_add_distrib,shift pq,shift pa,sum_const,card_range,smul_eq_mul,
    mul_comm n] at sum
  change ∑ i ∈ range n, a i < _ at small
  omega

end E612.Odd.Loads
