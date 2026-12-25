import Odd.MarkWord

/-! Two consecutive widths and at most one marker. A legal transition
checks the central layer and both demands made by its neighbours. -/
namespace E612.Odd.Mark
open Scalar Circuit
variable {r t Q d n : ℕ} {a u : ℕ → ℕ} {T : ℕ → Tag Q}

abbrev Badge (Q : ℕ) := Option (Bool × Stamp Q)
abbrev Node (d Q : ℕ) := Fin (2*d+1) × Fin (2*d+1) × Badge Q

def join (X Y : Tag Q) : Badge Q :=
  match X,Y with
  | some s,_ => some (false,s)
  | _,some s => some (true,s)
  | _,_ => none

def fst (z : Badge Q) : Tag Q :=
  match z with
  | some (false,s) => some s
  | _ => none

def snd (z : Badge Q) : Tag Q :=
  match z with
  | some (true,s) => some s
  | _ => none

theorem get {X Y : Tag Q} (h : X=none ∨ Y=none) : fst (join X Y)=X ∧ snd (join X Y)=Y := by
  cases X <;> cases Y <;> simp_all [fst,snd,join]

def cost (x : Node d Q) : ℕ := x.1.val
def ahead (x : Node d Q) : ℕ := x.2.1.val
def first (x : Node d Q) : Tag Q := fst x.2.2
def next (x : Node d Q) : Tag Q := snd x.2.2

def edge (r : ℕ) (x y : Node d Q) :=
  ahead x = cost y ∧ next x = first y ∧ 0 < cost x ∧ d < cost x+cost y+ahead y ∧
    test r (cost x) (cost y) (ahead y) (cost x+cost y+ahead y-d) (first x) (first y) (next y)

instance (r : ℕ) : DecidableRel (@edge d Q r) := by
  intro x y;unfold edge;infer_instance

theorem lift (hr : 2 ≤ r) (h : Word (2*r) d n a u)
    (bad : failed r t n a) (le : ∀ i, a i ≤ 2*d) :
    ∃ x : ℕ → Node d (limit r d), loop (edge r) cost (r*t) n x := by
  obtain ⟨T,rep,e⟩ := mark hr h
  let x : ℕ → Node d (limit r d) := fun i => (⟨a i,Nat.lt_succ_of_le (le i)⟩,⟨a (i+1),Nat.lt_succ_of_le (le _)⟩,
    join (T i) (T (i+1)))
  have tags (i : ℕ) : first (x i) = T i ∧ next (x i) = T (i+1) :=
    get (adjacent (e i).1 (e (i+1)).1 (h.pair i))
  refine ⟨x,h.pos,?_,?_,bad⟩
  · intro i
    simp [x,show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),rep i,rep (i+1)]
  intro i
  refine ⟨rfl,((tags i).2.trans (tags (i+1)).1.symm),h.live i,?_,?_⟩
  · change d < a i+a (i+1)+a (i+2)
    rw [h.eq];exact Nat.lt_add_of_pos_right (h.full _)
  rw [(tags i).1,(tags (i+1)).1,(tags (i+1)).2]
  change test r (a i) (a (i+1)) (a (i+2)) (a i+a (i+1)+a (i+2)-d) _ _ _
  rw [h.eq,Nat.add_sub_cancel_left]
  exact complete hr h e i

theorem recover (hr : 2 ≤ r) {x : ℕ → Node d Q} (l : loop (edge r) cost (r*t) n x) :
    ∃ a, Word (2*r) d n a (excess d n a) ∧ failed r t n a ∧ ∀ i, a i ≤ 2*d := by
  let a (i) := cost (x i)
  let T (i) := first (x i)
  let u := excess d n a
  obtain ⟨pos,per,go,bad⟩ := l
  have pa : Function.Periodic a n := fun i => congrArg cost (per i)
  have pt : Function.Periodic T n := fun i => congrArg first (per i)
  have pu : Function.Periodic u n := by
    intro i
    unfold u excess
    rw [show i+n+(n-1)=i+(n-1)+n by omega,show i+n+1=i+1+n by omega,pa _,pa _,pa _]
  have all (i : ℕ) :
      d < a i+a (i+1)+a (i+2) ∧
      test r (a i) (a (i+1)) (a (i+2)) (a i+a (i+1)+a (i+2)-d) (T i) (T (i+1)) (T (i+2)) := by
    have e := (go i).2.2.2
    rw [(go (i+1)).1,(go (i+1)).2.1] at e
    exact e
  have val (i : ℕ) : u (i+1) = a i+a (i+1)+a (i+2)-d := by
    unfold u excess;rw [show i+1+(n-1)=i+n by omega,pa i]
  refine ⟨a,show Word (2*r) d n a u from to_word hr pos pa pu pt (fun i => (go i).2.2.1) ?_ ?_ ?_,bad,
    fun i => Nat.le_of_lt_succ (x i).1.isLt⟩
  · intro i
    have e : 0 < u (i+(n-1)+1) := by rw [val];exact Nat.sub_pos_of_lt (all _).1
    rwa [show i+(n-1)+1=i+n by omega,pu i] at e
  · intro i;rw [val,Nat.add_sub_of_le (all _).1.le]
  intro i;rw [val];exact (all i).2
end E612.Odd.Mark
