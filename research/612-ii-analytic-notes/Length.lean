import Guard
/-! Length of all positive cuts and the high-ratio cutoff. -/
namespace E612.Alternating
set_option maxHeartbeats 2300000
set_option linter.unusedVariables false
variable {r d a b x y z t : Int}

theorem startDrop (hr : 2≤r) (hy : 1≤y) (hb : 1≤b)
    (f : r*(a-z) ≤ y-b-2) : a-z≤y-2 := by
  by_cases e : y-1≤a-z
  · have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤a-z by omega)
    grind
  omega

theorem nextDrop (hr : 2≤r) (hd : d≤2*r*r+3*r) (hx : 1≤x) (hb : 1≤b)
    (dom : x+y<a) (incoming : t<y) (pair : r*(a+t)+2≤d+x)
    (f : r*(a-z) ≤ y-b-2) : a-z+t≤y-1 := by
  by_cases e : y≤a-z+t
  · have h : r*(y-t)≤y-b-2 := by
      have := Int.mul_nonneg (show 0≤r by omega) (show 0≤(a-z)-(y-t) by omega)
      grind
    have u : r+2≤t := by
      have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤y-t-1 by omega)
      grind
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤a+t-(x+2*r+6) by omega)
    have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤x by omega)
    grind
  omega

variable {H L A X : Seq} {k i n : Nat}
def Inlet (r d : Int) (H L : Seq) (i : Nat) (t : Int) :=
  1≤t ∧ t<L (i+1) ∧ r*(H i+t)+2≤d+L i

theorem nextInlet (u : Chain r d H L A X k) (live : ∀ j, j≤k → 1≤X j)
    (len : i+4≤k) (pk : peak H L (i+3)) :
    Inlet r d H L (i+3) (H (i+2)) := by
  have h := (guardRear u (i:=i+2) (by omega) pk).1
  refine ⟨u.hi _ (by omega),h,?_⟩
  have v := u.even (i+2) (by omega)
  have := u.pos (i+2) (by omega)
  have := u.pos (i+3) (by omega)
  have := live (i+3) (by omega)
  rw [Int.mul_add]
  simp only [Nat.add_assoc,Nat.reduceAdd] at v
  omega

theorem consume (u : Chain r d H L A X k) (len : i+(n+3)≤k) (sur : 0<gain H L i (n+3))
    (e : (t=0 ∧ a=3) ∨ (Inlet r d H L i t ∧ a=2)) :
    gain H L i (n+3)+t+a ≤ gain H L (i+3) n+H (i+2) := by
  obtain ⟨f,_⟩ := across (u.odd i (by omega)) (u.even i (by omega))
    (u.odd (i+1) (by omega)) (u.neg i (by omega)) (u.pos i (by omega))
    (u.pos (i+1) (by omega)) (u.neg (i+2) (by omega))
  have first := head u len sur
  have bx := (guardFront u (i:=i) (by omega) (by unfold peak; omega)).1
  have h := u.hi (i+1) (by omega)
  have x := u.lo i (by omega)
  have y := u.lo (i+1) (by omega)
  rw [gain,gain,gain]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  rcases e with ⟨e,w⟩|⟨⟨p,q,z⟩,w⟩
  · have := startDrop u.rank y h f
    omega
  · have := nextDrop u.rank u.bound x h (by omega) q z f
    omega

theorem tailLength (u : Chain r d H L A X k) (live : ∀ j, j≤k → 1≤X j)
    (len : i+(3*n+1)≤k) (sur : 0<gain H L i (3*n+1)) (ent : Inlet r d H L i t) :
    r*(gain H L i (3*n+1)+t+2*(n:Int)+3) < d := by
  induction n generalizing i t with
  | zero =>
    obtain ⟨p,q,w⟩ := ent
    have hr := u.rank
    have := u.lo i (by omega)
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤L (i+1)-t-1 by omega)
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤t-1 by omega)
    have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤L i-1 by omega)
    simp only [gain,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    grind
  | succ n ih =>
    rw [show 3*(n+1)+1=3*n+1+3 by omega] at len sur ⊢
    have v := trim u len sur
    have z : 0<gain H L (i+3) (3*n+1) := by omega
    have q := head u (i:=i+3) (by omega) z
    have p := nextInlet u live (i:=i) (by omega) (by unfold peak; omega)
    have s := ih (by omega) z p
    have c := consume u len sur (t:=t) (a:=2) (.inr ⟨ent,rfl⟩)
    exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by omega)
      (show 0≤r by have := u.rank; omega)) s

theorem lengthBound (u : Chain r d H L A X k) (live : ∀ j, j≤k → 1≤X j)
    (len : i+(3*(n+1)+1)≤k) (sur : 0<gain H L i (3*(n+1)+1)) :
    r*(gain H L i (3*(n+1)+1)+2*((n:Int)+1)+4) < d := by
  rw [show 3*(n+1)+1=3*n+1+3 by omega] at len sur ⊢
  have v := trim u len sur
  have z : 0<gain H L (i+3) (3*n+1) := by omega
  have q := head u (i:=i+3) (by omega) z
  have p := nextInlet u live (i:=i) (by omega) (by unfold peak; omega)
  have s := tailLength u live (by omega) z p
  have c := consume u len sur (t:=0) (a:=3) (.inl ⟨rfl,rfl⟩)
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by omega)
    (show 0≤r by have := u.rank; omega)) s

theorem length9 (u : Chain r (27*r-9) H L A X k) (live : ∀ j, j≤k → 1≤X j)
    (len : i+n≤k) (sur : 0<gain H L i n) : n≤31 := by
  have m := (residue u len sur).1
  by_cases h : 31<n
  · let j := n/3-1
    have e : n=3*(j+1)+1 := by unfold j; omega
    rw [e] at len sur
    have w := lengthBound u live len sur
    have := Int.mul_nonneg (show 0≤r by have := u.rank; omega)
      (show 0≤gain H L i (3*(j+1)+1)+2*((j:Int)+1)+4-27 by omega)
    grind
  omega

theorem four (u : Chain r d H L A X k) (len : i+4≤k) (sur : 0<gain H L i 4)
    (p : 4*r*H i≤3*A i) (q : 4*r*H (i+3)≤3*A (i+3))
    (t : 3*X (i+2)≤2*r*L (i+2)) : False := by
  have w := (residue u len sur).2 1 (by decide)
  change gain H L i 4 ≤ H (i+3)-L (i+3)-L (i+4) at w
  have z := head u len sur
  have b := (guardFront u (i:=i) (by omega) (by unfold peak; omega)).1
  have c := (guardRear u (i:=i+2) (by omega)
    (by change L (i+3)+L (i+4)≤H (i+3); omega)).1
  have e1 := u.even i (by omega)
  have e2 := u.odd (i+1) (by omega)
  have e3 := u.odd (i+2) (by omega)
  have e4 := u.even (i+2) (by omega)
  have l := u.lo (i+1) (by omega)
  have m := u.lo (i+3) (by omega)
  have h := u.hi (i+1) (by omega)
  have h' := u.hi (i+2) (by omega)
  simp only [gain,Nat.add_assoc,Nat.reduceAdd] at sur c e2 e3 e4
  have hv : L (i+1)+L (i+3)≤H i + H (i+3)-L (i+2) := by omega
  have := Int.mul_nonneg (show 0≤4*r-3 by have := u.rank; omega)
    (show 0≤L (i+1)+L (i+3) by omega)
  have := Int.mul_nonneg (show 0≤4*r by have := u.rank; omega)
    (show 0≤H i + H (i+3)-L (i+2)-(L (i+1)+L (i+3)) by omega)
  grind

theorem highLevel (u : Chain r d H L A X k)
    (p : ∀ j, j<k → 4*r*H j≤3*A j) (q : ∀ j, j≤k → 3*X j≤2*r*L j)
    (len : i+n≤k) (sur : 0<gain H L i n) : n=1 := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    have e := (residue u len sur).1
    by_cases l : n≤3
    · omega
    have t : 4≤n := by omega
    let m := n-3
    have w : n=m+3 := by unfold m; omega
    rw [w] at len sur
    have s := trim u len sur
    have b := ih m (by omega) (i:=i+3) (by omega) (by omega)
    have d' : n=4 := by omega
    have v : 0<gain H L i 4 := by rw [show 4=m+3 by omega]; exact sur
    exact (four u (by omega) v (p _ (by omega)) (p _ (by omega)) (q _ (by omega))).elim
end E612.Alternating

