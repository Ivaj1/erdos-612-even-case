import TileSeam
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}

def finish (r t : Int) (T : Tile) (X : Face) := T.f-t*r+need X T.last
def offer (r t : Int) (X : Face) (u : Int) : Prop :=
  u=0 ∨ ∃ n W, (∀ i, i≤n → Local r (t*(3*r-1)) (W i)) ∧
    u=total (fare r t W) 0 n+finish r t (W n) X

theorem agree {V W : Nat → Tile} (r t : Int) (h : ∀ j, i≤j → j≤i+n → V j=W j) :
    total (fare r t V) i n=total (fare r t W) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (i:=i+1) (by intro j a b; exact h j (by omega) (by omega))]
    unfold fare;rw [h i (by omega) (by omega),h (i+1) (by omega) (by omega)]

theorem back (h : ¬Large.Counter r t) (p : ∀ i, i≤n → Local r (t*(3*r-1)) (W i)) :
    0≤total (fare r t W) 0 n+finish r t (W n) (W 0).head := by
  let V := fun i => W (i%(n+1))
  have a (i : Nat) (b : i≤n) : V i=W i := by unfold V;rw [Nat.mod_eq_of_lt (by omega)]
  have c : Loop r t (n+1) V := by
    refine ⟨by omega,?_,?_⟩
    · intro i;unfold V;rw [Nat.add_mod_right]
    intro i;exact p _ (by have := Nat.mod_lt i (show 0<n+1 by omega);omega)
  have d : 0≤total (fare r t V) 0 (n+1) := by
    by_cases z : total (fare r t V) 0 (n+1)<0
    · exact False.elim (h (negative c z))
    omega
  have m : V (n+1)=W 0 := by simp [V]
  rw [HalfCore.join _ _ n 1,agree (V:=V) (W:=W) r t (by intro j s b;exact a j (by omega)),
      Nat.zero_add,total,total,Int.add_zero] at d
  unfold fare at d
  rw [a n (by omega),m] at d
  exact d

theorem bottom (h : ¬Large.Counter r t) (z : 0<d) (eq : d=t*(3*r-1)) (p : offer r t X u) :
    -8*d≤u := by
  rcases p with p|⟨n,W,q,e⟩
  · omega
  have h0 := q 0 (by omega)
  have hn := q n (by omega)
  have := h0.a0.2;have := h0.b0.2;have := h0.c0.2;have := h0.e0.2
  have := hn.b0.1;have := hn.c0.1;have := hn.e0.1;have := hn.f0.1
  have m : need (W 0).head (W n).last≤8*d := by
    simp only [need,Tile.head,Tile.last];omega
  have q1 : 0≤need X (W n).last := by unfold need;omega
  have v := back h q
  unfold finish at e v;omega

theorem append (v : Local r (t*(3*r-1)) T) (p : offer r t T.head u) :
    offer r t T.last (u+T.f-t*r) := by
  right
  have z : need T.last T.last=0 := by unfold need;omega
  rcases p with p|⟨n,W,q,e⟩
  · exact ⟨0,fun _=>T,fun _ _=>v,by simp [total,finish,z,p]⟩
  let V := fun i => if i≤n then W i else T
  have a (i : Nat) (b : i≤n) : V i=W i := by simp [V,b]
  have b : V (n+1)=T := by simp [V,show ¬n+1≤n by omega]
  refine ⟨n+1,V,?_,?_⟩
  · intro i hi
    by_cases s : i≤n
    · rw [a i s];exact q i s
    rw [show i=n+1 by omega,b];exact v
  rw [HalfCore.join _ _ n 1,agree (V:=V) (W:=W) r t (by intro j s l;exact a j (by omega)),
      Nat.zero_add,total,total,Int.add_zero,b]
  have d : fare r t V n=finish r t (W n) T.head := by
    unfold fare;rw [a n (by omega),b];rfl
  rw [d];unfold finish at *;rw [z];omega

theorem compare (p : offer r t X u) (Y : Face) :
    ∃ w, offer r t Y w ∧ w≤u+need Y X := by
  rcases p with p|⟨n,W,q,e⟩
  · exact ⟨0,Or.inl rfl,by unfold need;omega⟩
  refine ⟨_,Or.inr ⟨n,W,q,rfl⟩,?_⟩
  have := triangle Y X (W n).last;unfold finish at *;omega
end E612.Fold
