import Alternating
/-! Local paid gaps around an omitted dominant high. -/
namespace E612.Alternating
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {r d a b c x y z : Int}

theorem guardTwo (hr : 2≤r) (hx : 1≤x) (hb : 1≤b) (hy : 1≤y)
    (f : r*(a-z) ≤ y-b-2) (g : r*(b-x) ≤ y-a-2) (dom : x+y≤a) :
    b<x ∧ b+2≤z := by
  have bx : b<x := by
    by_cases e : x≤b
    · have := Int.mul_nonneg (show 0≤r by omega) (show 0≤b-x by omega)
      omega
    omega
  by_cases e : z≤b+1
  · have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤a-z by omega)
    grind
  omega

theorem guardThree (hr : 2≤r) (hd : d≤2*r*r+3*r) (hx : 1≤x) (hb : 1≤b) (hy : 1≤y)
    (f : r*(a-z) ≤ y-b-2) (g : r*(b-x) ≤ y-a-2)
    (h : r*(c-y) ≤ z-b-2) (w : r*(a+b+c)+3 ≤ d+y+z-b) (dom : x+y≤a) :
    b+c≤z := by
  have bx := (guardTwo hr hx hb hy f g dom).1
  by_cases e : z<b+c
  · have h1 : 2*r ≤ y+z-2*b-4 := by
      have := Int.mul_nonneg (show 0≤r by omega) (show 0≤(a-z)+(c-y)-2 by omega)
      grind
    have h2 : 2*r+8≤a+c := by omega
    have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤a+c-(2*r+8) by omega)
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤b-1 by omega)
    grind
  omega

variable {H L A X : Seq} {k i n : Nat}
def peak (H L : Seq) (i : Nat) := L i+L (i+1)≤H i

theorem guardFront (u : Chain r d H L A X k) (len : i+2≤k) (p : peak H L i) :
    H (i+1)<L i ∧ H (i+1)+2≤L (i+2) := by
  obtain ⟨f,g⟩ := across (u.odd i (by omega)) (u.even i (by omega))
    (u.odd (i+1) (by omega)) (u.neg i (by omega)) (u.pos i (by omega))
    (u.pos (i+1) (by omega)) (u.neg (i+2) len)
  exact guardTwo u.rank (u.lo i (by omega)) (u.hi (i+1) (by omega)) (u.lo (i+1) (by omega)) f g p

theorem guardRear (u : Chain r d H L A X k) (len : i+2≤k) (p : peak H L (i+1)) :
    H i<L (i+2) ∧ H i+2≤L i := by
  obtain ⟨f,g⟩ := across (u.odd i (by omega)) (u.even i (by omega))
    (u.odd (i+1) (by omega)) (u.neg i (by omega)) (u.pos i (by omega))
    (u.pos (i+1) (by omega)) (u.neg (i+2) len)
  exact guardTwo u.rank (u.lo (i+2) len) (u.hi i (by omega)) (u.lo (i+1) (by omega)) g f
    (by unfold peak at p; simp only [Nat.add_assoc,Nat.reduceAdd] at p; omega)

theorem guardLeft (u : Chain r d H L A X k) (len : i+3≤k) (p : peak H L i) :
    H (i+1)+H (i+2)≤L (i+2) := by
  obtain ⟨f,g⟩ := across (u.odd i (by omega)) (u.even i (by omega))
    (u.odd (i+1) (by omega)) (u.neg i (by omega)) (u.pos i (by omega))
    (u.pos (i+1) (by omega)) (u.neg (i+2) (by omega))
  have h := (across (u.odd (i+1) (by omega)) (u.even (i+1) (by omega))
    (u.odd (i+2) (by omega)) (u.neg (i+1) (by omega)) (u.pos (i+1) (by omega))
    (u.pos (i+2) (by omega)) (u.neg (i+3) (by omega))).2
  have t := u.even i (by omega)
  have v := u.odd (i+1) (by omega)
  have s := u.even (i+1) (by omega)
  have := u.pos i (by omega)
  have := u.pos (i+1) (by omega)
  have := u.pos (i+2) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h v s
  exact guardThree u.rank u.bound (u.lo i (by omega)) (u.hi (i+1) (by omega))
    (u.lo (i+1) (by omega)) f g h (by rw [Int.mul_add,Int.mul_add]; omega) p

theorem guardRight (u : Chain r d H L A X k) (len : i+3≤k) (p : peak H L (i+2)) :
    H i+H (i+1)≤L (i+1) := by
  obtain ⟨f,g⟩ := across (u.odd i (by omega)) (u.even i (by omega))
    (u.odd (i+1) (by omega)) (u.neg i (by omega)) (u.pos i (by omega))
    (u.pos (i+1) (by omega)) (u.neg (i+2) (by omega))
  obtain ⟨a,b⟩ := across (u.odd (i+1) (by omega)) (u.even (i+1) (by omega))
    (u.odd (i+2) (by omega)) (u.neg (i+1) (by omega)) (u.pos (i+1) (by omega))
    (u.pos (i+2) (by omega)) (u.neg (i+3) (by omega))
  have t := u.even i (by omega)
  have v := u.odd (i+1) (by omega)
  have s := u.even (i+1) (by omega)
  have := u.pos i (by omega)
  have := u.pos (i+1) (by omega)
  have := u.pos (i+2) (by omega)
  unfold peak at p
  simp only [Nat.add_assoc,Nat.reduceAdd] at a b v s p
  have := guardThree u.rank u.bound (u.lo (i+3) len) (u.hi (i+1) (by omega))
    (u.lo (i+2) (by omega)) b a f (by rw [Int.mul_add,Int.mul_add]; omega) (by omega)
  omega

theorem apart (u : Chain r d H L A X k) (len : i+2≤k) (p : peak H L i) : ¬peak H L (i+1) := by
  have := (guardFront u len p).2
  have := u.lo (i+1) (by omega)
  unfold peak
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega

theorem apart2 (u : Chain r d H L A X k) (len : i+3≤k) (p : peak H L i) : ¬peak H L (i+2) := by
  have := guardLeft u len p
  have := u.lo (i+3) len
  have := u.hi (i+1) (by omega)
  unfold peak
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega
end E612.Alternating
