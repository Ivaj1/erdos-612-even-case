import Odd.PortSide

/-! Edges test one central layer. At a shared cut the two adjacent edges
use opposite readings of the same symbol. The charge is on the centre. -/
namespace E612.Odd.Port
open Finset Scalar Circuit
open Mark (count due)
set_option maxHeartbeats 1800000
variable {r t d n : ℕ} {a u : ℕ → ℕ}

abbrev Node (d t : ℕ) := Fin (2*d+1) × Fin (2*d+1) × Code t
def cost (x : Node d t) := x.1.val
def ahead (x : Node d t) := x.2.1.val
def back (x : Node d t) : Node d t := (x.2.1,x.1,x.2.2.rev)
def edge (r : ℕ) (v w : Node d t) :=
  ahead v = cost w ∧ 0 < cost v ∧ 0 < cost w ∧ 0 < ahead w ∧
  test r (cost v) (cost w) (ahead w) (cost v+cost w+ahead w-d) v.2.2.rev w.2.2

instance (r : ℕ) : DecidableRel (@edge d t r) := by
  intro x y;unfold edge;infer_instance

@[simp] theorem twice (v : Node d t) : back (back v) = v := by simp [back]

theorem reverse {v w : Node d t} (e : edge r v w) : edge r (back w) (back v) := by
  obtain ⟨eq,a₁,a₂,a₃,h⟩ := e
  change cost w = ahead v ∧ 0 < ahead w ∧ 0 < ahead v ∧ 0 < cost v ∧
    test r (ahead w) (ahead v) (cost v) (ahead w+ahead v+cost v-d) w.2.2.rev.rev v.2.2.rev
  rw [eq,Fin.rev_rev,show ahead w+cost w+cost v=cost v+cost w+ahead w by omega]
  exact ⟨rfl,a₃,a₂,a₁,swap h⟩

theorem marks (b : Band r t d) (h : Word (2*r) d n a u) :
    ∃ T : ℕ → Code t, Function.Periodic T n ∧
      ∀ i, Seam r (a i) (u i) (a (i+1)) (u (i+1)) (T i) := by
  have p := h.pos
  have e (i : ℕ) := h.contacts (i+(n-1))
  have s (i : ℕ) := h.eq (i+(n-1))
  simp only [show ∀ i, i+(n-1)+1=i+n by intro;omega,
    show ∀ i, i+(n-1)+2=i+1+n by intro;omega,h.pa _,h.pu _] at e s
  have v (i : ℕ) : count (a i) (u i)*u i < a i+u i := by
    unfold count;rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (a i-1) (u i)
    have := h.live i
    omega
  have both (i : ℕ) : ∃ j : Code t, Seam r (a i) (u i) (a (i+1)) (u (i+1)) j := by
    have eq := s i
    have eq' := h.eq i
    apply seam b (h.live i) (h.live _) (h.full i) (h.full _) (h.pair i)
      (by omega) (by omega) (h.previous i).size (h.rule i).size
    · have h₁ : a i+_+due r (a i) (u i) (a (i+1)) (u (i+1)) ≤ count (a i) (u i)*u i :=
        (e i).2
      have := v i;omega
    have h₁ : a (i+1)+due r (a (i+1)) (u (i+1)) (a i) (u i)+_ ≤
        count (a (i+1)) (u (i+1))*u (i+1) := (h.contacts i).2
    have := v (i+1);omega
  choose T ht using both
  refine ⟨fun i => T (i%n),fun i => by simp,?_⟩
  intro i
  have f := ht (i%n)
  rwa [periodic_mod h.pa,periodic_mod h.pu,← periodic_mod h.pa (i%n+1),
    ← periodic_mod h.pu (i%n+1),Nat.mod_add_mod,periodic_mod h.pa,periodic_mod h.pu] at f

theorem lift (b : Band r t d) (h : Word (2*r) d n a u) (bad : failed r t n a)
    (le : ∀ i, a i ≤ 2*d) : ∃ v : ℕ → Node d t, loop (edge r) ahead (r*t) n v := by
  obtain ⟨T,rep,e⟩ := marks b h
  let v : ℕ → Node d t := fun i =>
    (⟨a i,Nat.lt_succ_of_le (le i)⟩,⟨a (i+1),Nat.lt_succ_of_le (le _)⟩,T i)
  refine ⟨v,h.pos,?_,?_,?_⟩
  · intro i
    simp [v,show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),rep i]
  · intro i
    refine ⟨rfl,h.live i,h.live _,h.live _,?_⟩
    change test r (a i) (a (i+1)) (a (i+2)) (a i+a (i+1)+a (i+2)-d) (T i).rev (T (i+1))
    rw [h.eq,Nat.add_sub_cancel_left]
    refine ⟨h.full _,(h.contacts i).1,(e i).2.1,(e (i+1)).1,?_⟩
    rw [(e i).2.2.2,(e (i+1)).2.2.1]
    exact (h.contacts i).2
  change ∑ i ∈ range n, a (i+1) < r*t*n
  rw [shift h.pa]
  exact bad

theorem recover {x : ℕ → Node d t} (l : loop (edge r) ahead (r*t) n x) :
    ∃ a, Word (2*r) d n a (excess d n a) ∧ failed r t n a ∧ ∀ i, a i ≤ 2*d := by
  let a (i) := cost (x i)
  let T (i) := (x i).2.2
  let u := excess d n a
  obtain ⟨pos,per,go,bad⟩ := l
  have pa : Function.Periodic a n := fun i => congrArg cost (per i)
  have pt : Function.Periodic T n := fun i => by simp only [T,per i]
  have pu : Function.Periodic u n := by
    intro i
    unfold u excess
    rw [show i+n+(n-1)=i+(n-1)+n by omega,show i+n+1=i+1+n by omega,pa _,pa _,pa _]
  have val (i : ℕ) : u (i+1) = a i+a (i+1)+a (i+2)-d := by
    unfold u excess;rw [show i+1+(n-1)=i+n by omega,pa i]
  have run (i : ℕ) : test r (a i) (a (i+1)) (a (i+2)) (u (i+1)) (T i).rev (T (i+1)) := by
    have e := (go i).2.2.2.2
    rw [(go (i+1)).1] at e
    rw [val];exact e
  have pre (i : ℕ) := run (i+(n-1))
  simp only [show ∀ i, i+(n-1)+1=i+n by intro;omega,
    show ∀ i, i+(n-1)+2=i+1+n by intro;omega,pa _,pu _,pt _] at pre
  refine ⟨a,⟨pos,pa,pu,fun i => (go i).2.1,fun i => (pre i).1,?_,?_⟩,?_,
    fun i => Nat.le_of_lt_succ (x i).1.isLt⟩
  · intro i
    have e := (run i).1
    change _ = d+u (i+1)
    rw [val] at e ⊢
    omega
  · intro i
    have q := (run i).2
    apply contact_pivot
    refine ⟨q.1,?_⟩
    have p := (pre i).2.2.2.1
    rw [← Fin.rev_rev (T i)] at p
    have l' := compatible (run i).1 q.2.1 p
    have r' := compatible (run i).1 q.2.2.1 (run (i+1)).2.2.1
    exact (Nat.add_le_add (Nat.add_le_add_left l' _) r').trans q.2.2.2
  have e : ∑ i ∈ range n, ahead (x i) = ∑ i ∈ range n, a (i+1) :=
    sum_congr rfl fun i _ => (go i).1
  rwa [e,shift pa] at bad
end E612.Odd.Port
