import CoveUnique
namespace E612.Cove
open Bridge Hill Bank Shore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

def row (a b t : Series) (i : Nat) : Nat → List Move
 | 0 => []
 | k+1 => mode a b t i::row a b t (i+1) k

theorem inside {e : Move} (h : e∈row a b t i k) :
    ∃ j, i≤j ∧ j<i+k ∧ e=mode a b t j := by
  induction k generalizing i with
  | zero => simp [row] at h
  | succ k ih =>
    rw [row,List.mem_cons] at h
    rcases h with h|h
    · exact ⟨i,by omega,by omega,h⟩
    obtain ⟨j,u,v,x⟩:=ih h
    exact ⟨j,by omega,by omega,x⟩

theorem sums (a b t : Series) (i k : Nat) :
    a i-a (i+k)=sum Move.dx (row a b t i k) ∧
    b (i+k)-b i=sum Move.dy (row a b t i k) ∧
    mass a b t (i+k)-mass a b t i=sum Move.fee (row a b t i k) := by
  induction k generalizing i with
  | zero => simp only [row,sum,Nat.add_zero];omega
  | succ k ih =>
    have :=ih (i+1)
    have :=extra a b t i
    rw [row,sum,sum,sum,show i+(k+1)=i+1+k by omega]
    simp only [mode,Move.dx,Move.dy,Move.fee];omega

theorem buffered (hr : 16≤r) (s : Jetty.Core r n a b t)
    (g : band a b t i j) (m : j<n) (v : mark r a b i=mark r a b j)
    (len : i+1+k=j) (u : List Move) (ord : List.Perm (row a b t (i+1) k) u) :
    Follows r (a j) (b j) (a (i+1)) (b (i+1)) u ∧
    sum Move.fee u=mass a b t j-mass a b t (i+1) ∧
    sum Move.bill u=sum Move.bill (row a b t (i+1) k) ∧
    (∀ e∈u, ∀ f∈u, e.q=f.q → e=f) := by
  have l:=s.line.on (i+1) (by omega)
  have h:=s.line.on j (by omega)
  have z:=sums a b t (i+1) k
  rw [len] at z
  refine ⟨reorder hr l.2.2 l.1 h.2.1 ?_ z.1 z.2.1 ord,
    (sumPerm ord Move.fee).symm.trans z.2.2.symm,(sumPerm ord Move.bill).symm,?_⟩
  · intro e q
    obtain ⟨d,x,y,rfl⟩:=inside q
    exact ride hr s.line g (by omega) (by omega) m v
  intro e h1 f h2 eq
  obtain ⟨d,x,y,rfl⟩:=inside (ord.mem_iff.mpr h1)
  obtain ⟨l,x1,y1,rfl⟩:=inside (ord.mem_iff.mpr h2)
  exact unique (l:=d) (h:=l) hr s g m v (by omega) (by omega) (by omega) (by omega) eq
end E612.Cove
