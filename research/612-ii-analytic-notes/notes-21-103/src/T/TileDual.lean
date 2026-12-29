import TileEnd
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}

def Paid (r t : Int) (P : Face → Int) :=
  ∀ T, Local r (t*(3*r-1)) T → P T.last-P T.head≤T.f-t*r
def Inc (P : Face → Int) := ∀ X Y, P X-P Y≤need X Y

-- Integer minimum by descent, as in Envelope.minimum.
theorem minimum (P : Int → Prop) (b : Int) (h : ∀ v, P v → b≤v)
    (u : Int) (n : Nat) (p : P u) (s : u≤b+n) : ∃ v, P v ∧ ∀ w, P w → v≤w := by
  induction n generalizing u with
  | zero => exact ⟨u,p,fun w pw => by have := h w pw; omega⟩
  | succ n ih =>
    by_cases t : ∃ v, P v ∧ v<u
    · obtain ⟨v,f,l⟩ := t; exact ih v f (by omega)
    exact ⟨u,p,fun w pw => by
      by_cases a : w<u
      · exact False.elim (t ⟨w,pw,a⟩)
      omega⟩

theorem prices (hr : 2≤r) (ht : 1≤t) (h : ¬Large.Counter r t) :
    ∃ P : Face → Int, Inc P ∧ Paid r t P ∧
      (∀ X, -8*(t*(3*r-1))≤P X ∧ P X≤0) ∧
      (∀ X, offer r t X (P X) ∧ ∀ v, offer r t X v → P X≤v) := by
  let d:=t*(3*r-1)
  have z : 0<d := Int.mul_pos ht (by omega)
  have lo (X : Face) (w : Int) := bottom (X:=X) (u:=w) h z rfl
  have a (X : Face) := minimum _ _ (lo X) 0 (8*d).toNat (Or.inl rfl) (by omega)
  let P := fun X => Classical.choose (a X)
  have s (X : Face) : offer r t X (P X) ∧ ∀ v, offer r t X v → P X≤v := Classical.choose_spec (a X)
  refine ⟨P,?_,?_,fun X=>⟨lo _ _ (s X).1,(s X).2 _ (Or.inl rfl)⟩,s⟩
  · intro X Y
    obtain ⟨w,p,u⟩ := compare (s Y).1 X
    have := (s X).2 _ p;omega
  intro T l
  have := (s T.last).2 _ (append l (s T.head).1)
  omega

theorem follow {P : Face → Int} (inc : Inc P) (pay : Paid r t P)
    (h : ∀ j, Local r (t*(3*r-1)) (W j)) (i n : Nat) :
    P (W (i+n)).head-P (W i).head≤total (fare r t W) i n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    have q := ih (i+1)
    have a := pay _ (h i);have b := inc (W (i+1)).head (W i).last
    rw [show i+(n+1)=i+1+n by omega,total];unfold fare move at q ⊢;omega

theorem trace {v w : Seq} (h : Boxes.Good r (t*(3*r-1)) n v w)
    (bound : ∀ i, v i≤2*(t*(3*r-1))) :
    Loop r t n (window v) ∧ total (fare r t (window v)) 0 n = total v 0 n-t*r*n := by
  have z (i : Nat) (j : Nat) : v (i+n+j)=v (i+j) := by rw [show i+n+j=i+j+n by omega,h.pf]
  refine ⟨⟨h.hn,?_,actual h bound⟩,?_⟩
  · intro i; unfold window; rw [h.pf i,z,z,z,z]
  have v1 (i k : Nat) : total (fare r t (window v)) i k=total v (i+4) k-t*r*k := by
    induction k generalizing i with
    | zero => simp [total]
    | succ k ih =>
      rw [total,total,ih,Int.natCast_succ,Int.mul_add,Int.mul_one]
      simp only [fare,move,window,need,Tile.head,Tile.last,Nat.add_assoc,Nat.reduceAdd]
      omega
  rw [v1,around h.pf]

theorem loopIff :
    Large.Counter r t ↔ ∃ n W, Loop r t n W ∧ total (fare r t W) 0 n<0 := by
  constructor
  · rintro ⟨n,v,w,k,p,q,h,l,s,b,g⟩
    have z : Boxes.Good r (t*(3*r-1)) n v w := ⟨k,p,q,fun i=>(h i).1,l,s,b⟩
    obtain ⟨i,u⟩ := trace z (fun i=>(h i).2)
    exact ⟨n,window v,i,by omega⟩
  rintro ⟨n,W,p,q⟩
  exact negative p q

theorem dual (hr : 2≤r) (ht : 1≤t) :
    ¬ Large.Counter r t ↔ ∃ P : Face → Int, Inc P ∧ Paid r t P := by
  constructor
  · intro h
    obtain ⟨P,a,b,_⟩ := prices hr ht h
    exact ⟨P,a,b⟩
  rintro ⟨P,a,b⟩ c
  obtain ⟨n,W,⟨_,p,q⟩,s⟩ := loopIff.mp c
  have u := follow a b q 0 n
  rw [p 0] at u;omega
end E612.Fold
