import CoveRows
namespace E612.Cove
open Bridge Hill Bank Shore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

def blocks : List Move → Nat
| [] => 0
| [_] => 1
| e::f::s => (if e=f then 0 else 1)+blocks (f::s)

def before (e f : Move) := decide (e.q≤f.q)

theorem runs {u : List Move} (e : Move) (s : (e::u).Pairwise (fun x y => before x y = true))
    (g : ∀ f∈e::u, f.light) (h : ∀ l∈e::u, ∀ m∈e::u, l.q=m.q → l=m) :
    (blocks (e::u):Int)≤118-e.q := by
  induction u generalizing e with
  | nil =>
    have :=Move.angles (g e (by simp))
    rw [blocks];omega
  | cons f u ih =>
    rw [List.pairwise_cons] at s
    have z := ih f s.2 (fun v p=>g v (List.mem_cons_of_mem _ p))
      (fun l p m b => h l (List.mem_cons_of_mem _ p) m (List.mem_cons_of_mem _ b))
    have y := s.1 f (by simp)
    simp only [before,decide_eq_true_eq] at y
    have x := h e (by simp) f (by simp)
    rw [blocks]
    by_cases v : e=f
    · rw [ite_eq_left v,v];omega
    rw [ite_eq_right v]
    have : e.q≠f.q := fun j => v (x j)
    omega

theorem blockBound {u : List Move} (so : u.Pairwise (fun x y => before x y = true))
    (good : ∀ e∈u, e.light) (h : ∀ e∈u, ∀ f∈u, e.q=f.q → e=f) : blocks u≤104 := by
  cases u with
  | nil => rw [blocks];omega
  | cons x y =>
    have :=runs x so good h
    have :=Move.angles (good x (by simp));omega

def Piece (r : Int) (a b t : Series) (i j : Nat) : Prop :=
  i≤j ∧ mark r a b i=mark r a b j ∧
  (i=j ∨ ∃ k u, i+1+k=j ∧ List.Perm (row a b t (i+1) k) u ∧
    Follows r (a j) (b j) (a (i+1)) (b (i+1)) u ∧
    sum Move.fee u=mass a b t j-mass a b t (i+1) ∧
    sum Move.bill u=sum Move.bill (row a b t (i+1) k) ∧
    u.Pairwise (fun x y => before x y = true) ∧ blocks u≤104)

theorem one (hr : 16≤r) (s : Jetty.Core r n a b t)
    (g : band a b t i j) (lo : i≤j) (m : j<n) (v : mark r a b i=mark r a b j) :
    Piece r a b t i j := by
  refine ⟨lo,v,?_⟩
  by_cases eq : i=j
  · exact Or.inl eq
  let k:=j-(i+1)
  let u:=List.mergeSort (row a b t (i+1) k) before
  have w : List.Perm (row a b t (i+1) k) u := (List.mergeSort_perm _ before).symm
  have so : u.Pairwise (fun x y => before x y = true) := by
    apply List.pairwise_mergeSort (le:=before)
    · intro a b c
      simp only [before,decide_eq_true_eq];omega
    intro a b
    simp only [before,Bool.or_eq_true,decide_eq_true_eq];omega
  have len : i+1+k=j := by unfold k;omega
  obtain ⟨e,p,c,h⟩:=buffered hr s g m v len u w
  refine Or.inr ⟨k,u,len,w,e,p,c,so,?_⟩
  have good : ∀ e∈u, e.light := by
    intro e h
    obtain ⟨l,l1,l2,rfl⟩:=inside (w.mem_iff.mpr h)
    exact g l (by omega) (by omega)
  exact blockBound so good h
end E612.Cove
