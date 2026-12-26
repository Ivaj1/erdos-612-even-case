import Odd.PortInterval

/-! The uncompressed six-layer transition system has a complete price
dual at every admissible rank. This removes the size conditions of
Port.Band from price_iff, without claiming the Band state count. -/
namespace E612.Odd.Jump
open Port Scalar Circuit Finset
set_option maxHeartbeats 3200000

abbrev Symbol (d : ℕ) := Fin (2*d+1) × Fin (6*d+1)
abbrev Pair (d : ℕ) := Symbol d × Symbol d
variable {r d H t n : ℕ}

def wid (a : Symbol d) : ℕ := a.1.val
def excessOf (a : Symbol d) : ℕ := a.2.val
def centre (v : Pair d) := wid v.2

def link (r : ℕ) (v w : Pair d) :=
  v.2=w.1 ∧ Frame r d (wid v.1) (wid v.2) (wid w.2)
    (excessOf v.1) (excessOf v.2) (excessOf w.2)

theorem unroll (hr : 2≤r) (ht : 0<t) (hd : d=t*(3*r-1))
    {x : ℕ → Pair d} (h : loop (link r) centre (r*t) n x) : ¬Claim r d := by
  obtain ⟨pn,rep,moves,deficit⟩ := h
  let a := fun i => wid (x i).1
  let u := fun i => excessOf (x i).1
  have eq (i) : (x i).2 = (x (i+1)).1 := (moves i).1
  have localFrame (i) : Frame r d (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) := by
    have f := (moves i).2
    rw [eq,eq] at f
    exact f
  have w : Word (2*r) d n a u := by
    refine ⟨pn,fun i => by unfold a;rw [rep],fun i => by unfold u;rw [rep],?_,?_,?_,?_⟩
    · intro i;exact (localFrame i).1
    · intro i;exact (localFrame i).2.2.2.2.2.2.1
    · intro i;exact (localFrame i).2.2.2.2.2.2.2.2.2.1
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,_⟩ := localFrame i
    exact contact_pivot c
  apply w.refute hr ht hd
  unfold failed
  rw [← shift w.pa]
  simpa only [centre,eq] using deficit

def embed (d v : ℕ) (a : Letter) : Symbol d :=
  (⟨min (a.1-v) (2*d),by omega⟩,⟨min a.2 (6*d),by omega⟩)

theorem required (hr : 2≤r) (ht : 0<t) (hd : d=t*(3*r-1)) (yes : Claim r d) (H : ℕ) :
    ∃ P, Port.Good H r t P := by
  classical
  have h := (detect (A:=Pair d) (link r) centre (r*t)).mpr (by
    rintro ⟨_,_,_,l⟩
    exact unroll hr ht hd l yes)
  obtain ⟨g,b⟩ := (Relax.evaluate_iff _ _ _ _).mp h
  let v := (H-r)*t
  let e := embed d v
  refine ⟨fun i j => (g (e i,e j)).val,?_⟩
  intro i j k hit
  have hk := hit.1
  obtain ⟨_,ix,jx,kx,o⟩ := hit
  rw [← hd] at o
  have f := (frame_iff hr).mpr o
  change Frame r d (i.1-v) (j.1-v) (k.1-v) i.2 j.2 k.2 at f
  change v<j.1 at jx
  have ⟨xi,xu,yi,yu,zi,zu,_,_,_,sum,_,l,_,u,_⟩ := f
  have f₁ : wid (e i)=i.1-v := min_eq_left xu
  have f₂ : wid (e j)=j.1-v := min_eq_left yu
  have f₃ : wid (e k)=k.1-v := min_eq_left zu
  have p : excessOf (e i)=i.2 := min_eq_left (by omega)
  have q : excessOf (e j)=j.2 := min_eq_left (by omega)
  have w : excessOf (e k)=k.2 := min_eq_left (by omega)
  have go : link r (e i,e j) (e j,e k) := by
    refine ⟨rfl,?_⟩
    simp only [f₁,f₂,f₃,p,q,w]
    exact f
  have cost := b _ _ go
  change _ ≤ wid (e j) + _ at cost
  rw [f₂] at cost
  have same : H*t=r*t+v := by unfold v;rw [← Nat.add_mul,Nat.add_sub_of_le hk]
  unfold Pays
  dsimp only
  exact_mod_cast (show (g (e i,e j)).val+H*t ≤ (g (e j,e k)).val+j.1 by omega)

theorem price_iff_all (hr : 2≤r) (ht : 0<t) (hd : d=t*(3*r-1)) (top : r≤H) :
    Claim r d ↔ ∃ P, Port.Good H r t P :=
  ⟨fun h => required hr ht hd h H,fun ⟨P,h⟩ => Port.sufficient hr ht hd top P h⟩

end E612.Odd.Jump
